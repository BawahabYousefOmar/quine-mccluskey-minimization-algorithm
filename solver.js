function parse(source) {
  const lines = source.replace(/\r\n?/g, '\n').split('\n').map(line => line.trim());
  while (lines.length > 3 && lines.at(-1) === '') lines.pop();
  if (lines.length < 2 || lines.length > 3 || !/^\d{1,2}$/.test(lines[0])) {
    throw new Error('Enter the variable count, terms, and optional don’t-cares on separate lines.');
  }
  const count = Number(lines[0]);
  if (count < 1 || count > 20) throw new Error('Use 1 to 20 variables.');
  const size = 2 ** count;
  const kind = lines[1][0] === 'M' ? 'M' : 'm';
  const readTerms = (line, prefix) => {
    const terms = new Set();
    if (!line) return terms;
    for (const entry of line.split(',')) {
      const token = entry.trim();
      if (!prefix.test(token)) throw new Error(`Invalid term: ${token || '(empty)'}.`);
      const value = Number(token.slice(1));
      if (value >= size) throw new Error(`${token} is outside the range 0–${size - 1}.`);
      if (terms.has(value)) throw new Error(`${token} appears more than once.`);
      terms.add(value);
    }
    return terms;
  };
  const terms = readTerms(lines[1], kind === 'M' ? /^M\d+$/ : /^m\d+$/);
  const dontCares = readTerms(lines[2], /^[dD]\d+$/);
  for (const value of dontCares) {
    if (terms.has(value)) throw new Error(`Term ${value} is also listed as a don’t-care.`);
  }
  const minterms = kind === 'm' ? [...terms] : [];
  if (kind === 'M') {
    for (let value = 0; value < size; value++) {
      if (!terms.has(value) && !dontCares.has(value)) minterms.push(value);
    }
  }
  return { count, size, minterms: minterms.sort((a, b) => a - b), dontCares };
}

function minimize(source) {
  const { count, size, minterms, dontCares } = parse(source);
  const variables = 'ABCDEFGHIJKLMNOPQRST'.slice(0, count).split('');
  const primes = [];
  if (minterms.length && minterms.length + dontCares.size === size) {
    primes.push({ value: 0, dash: size - 1 });
  } else if (minterms.length) {
    let groups = new Map([[0, new Set(minterms.concat([...dontCares]))]]);
    while (groups.size) {
      const next = new Map();
      for (const [dash, values] of groups) {
        for (const value of values) {
          let merged = false;
          for (let bit = 1; bit < size; bit *= 2) {
            if ((dash & bit) || !values.has(value ^ bit)) continue;
            merged = true;
            if (value & bit) continue;
            const nextDash = dash | bit;
            if (!next.has(nextDash)) next.set(nextDash, new Set());
            next.get(nextDash).add(value);
          }
          if (!merged) primes.push({ value, dash });
        }
      }
      groups = next;
    }
  }

  const on = new Set(minterms);
  const chart = new Map(minterms.map(value => [value, []]));
  for (const prime of primes) {
    prime.cover = [];
    for (let subset = prime.dash; ; subset = (subset - 1) & prime.dash) {
      const value = prime.value | subset;
      if (on.has(value)) prime.cover.push(value);
      if (subset === 0) break;
    }
    prime.pattern = variables.map((_, i) => {
      const bit = 1 << (count - i - 1);
      return prime.dash & bit ? '-' : Number(Boolean(prime.value & bit));
    }).join('');
    prime.literals = variables.flatMap((name, i) => prime.pattern[i] === '-'
      ? [] : [{ name, inverted: prime.pattern[i] === '0' }]);
  }
  const rows = primes.filter(prime => prime.cover.length).sort((a, b) => a.pattern.localeCompare(b.pattern));
  rows.forEach((prime, index) => prime.cover.forEach(value => chart.get(value).push(index)));
  const essential = new Set([...chart.values()].filter(indices => indices.length === 1).flat());
  const covered = new Set([...essential].flatMap(index => rows[index].cover));
  const uncovered = minterms.filter(value => !covered.has(value));
  const candidates = uncovered.slice().sort((a, b) => chart.get(a).length - chart.get(b).length);
  const rowCoverage = rows.map(prime => new Set(prime.cover));
  let bestSize = Infinity;
  let bestLiterals = Infinity;
  let best = [];
  const visited = new Set();

  // Each uncovered minterm contributes a clause of interchangeable covering primes.
  // Search only choices that satisfy the next unsatisfied clause.
  function search(selected, remaining, literals) {
    const size = selected.length;
    if (size > bestSize || (size === bestSize && (remaining.length || literals > bestLiterals))) return;
    const ordered = selected.slice().sort((a, b) => a - b);
    const key = ordered.join(',');
    if (visited.has(key)) return;
    visited.add(key);
    if (!remaining.length) {
      if (size < bestSize || literals < bestLiterals) best = [];
      bestSize = size;
      bestLiterals = literals;
      best.push(ordered);
      return;
    }
    // Clauses sharing no candidate row each require a separate implicant.
    const used = new Set();
    let lowerBound = 0;
    for (const value of remaining) {
      const indices = chart.get(value);
      if (indices.some(index => used.has(index))) continue;
      lowerBound++;
      if (size + lowerBound > bestSize) return;
      indices.forEach(index => used.add(index));
    }
    const branches = chart.get(remaining[0]).map(index => ({
      index,
      remaining: remaining.filter(value => !rowCoverage[index].has(value)),
    })).sort((a, b) => a.remaining.length - b.remaining.length);
    for (const branch of branches) {
      search([...selected, branch.index], branch.remaining, literals + rows[branch.index].literals.length);
    }
  }
  search([], candidates, 0);
  const expression = prime => prime.literals.map(({ name, inverted }) => name + (inverted ? "′" : '')).join('') || '1';
  return {
    mintermCount: minterms.length,
    uncovered,
    primes: rows.map((prime, index) => ({ ...prime, expression: expression(prime), essential: essential.has(index) })),
    solutions: best.map(indices => {
      const cover = [...essential, ...indices].sort((a, b) => a - b).map(index => rows[index]);
      return {
        cover,
        sop: cover.map(expression).join(' + ') || '0',
        nand: nandExpression(cover),
        verilog: verilog(variables, cover),
      };
    }),
  };
}

function nandExpression(cover) {
  if (!cover.length) return '0';
  if (!cover[0].literals.length) return '1';
  const nand = values => `NAND(${(values.length === 1 ? [values[0], values[0]] : values).join(', ')})`;
  return nand(cover.map(prime => nand(prime.literals.map(({ name, inverted }) => inverted ? nand([name]) : name))));
}

function verilog(variables, cover) {
  const lines = [`module minimized(input ${variables.join(', ')}, output F);`];
  if (!cover.length || !cover[0].literals.length) {
    lines.push(`  assign F = 1'b${Number(Boolean(cover.length))};`);
  } else {
    const inverted = new Set(cover.flatMap(prime => prime.literals.filter(literal => literal.inverted).map(literal => literal.name)));
    for (const name of inverted) lines.push(`  wire n${name};`, `  not inv_${name}(n${name}, ${name});`);
    const outputs = cover.map((prime, index) => {
      const inputs = prime.literals.map(({ name, inverted }) => inverted ? `n${name}` : name);
      if (inputs.length === 1) return inputs[0];
      const output = `term_${index + 1}`;
      lines.push(`  wire ${output};`, `  and product_${index + 1}(${output}, ${inputs.join(', ')});`);
      return output;
    });
    lines.push(outputs.length === 1 ? `  buf result(F, ${outputs[0]});` : `  or result(F, ${outputs.join(', ')});`);
  }
  return [...lines, 'endmodule', ''].join('\n');
}

self.onmessage = ({ data }) => {
  try {
    self.postMessage({ result: minimize(data) });
  } catch (error) {
    self.postMessage({ error: error.message });
  }
};
