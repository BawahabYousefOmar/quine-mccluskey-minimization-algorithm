const find = id => document.getElementById(id);
const input = find('circuit');
const status = find('status');
const solution = find('solution');
const example = '3\nm1,m3,m6,m7\nd0,d5';
let worker;
let timer;
let results;
let downloadUrl;

function report(message, error = false) {
  status.textContent = message;
  status.classList.toggle('error', error);
}

function stop() {
  worker?.terminate();
  worker = undefined;
  clearTimeout(timer);
  find('run').disabled = false;
  find('cancel').hidden = true;
}

function showSolution() {
  const current = results.solutions[Number(solution.value)];
  find('sop').textContent = `F = ${current.sop}`;
  find('nand').textContent = `F = ${current.nand}`;
  find('verilog').textContent = current.verilog;
  if (downloadUrl) URL.revokeObjectURL(downloadUrl);
  downloadUrl = URL.createObjectURL(new Blob([current.verilog], { type: 'text/plain' }));
  find('download').href = downloadUrl;
  find('download').download = `minimized-${Number(solution.value) + 1}.v`;
}

function showResults(data) {
  results = data;
  solution.replaceChildren(...data.solutions.map((_, i) => new Option(`Solution ${i + 1}`, i)));
  find('choices').hidden = data.solutions.length < 2;
  find('count').textContent = `${data.solutions.length} ${data.solutions.length === 1 ? 'solution' : 'solutions'}`;
  find('uncovered').textContent = data.uncovered.length
    ? `Minterms left after essential implicants: ${data.uncovered.join(', ')}`
    : 'Essential implicants cover every minterm.';
  const rows = document.createDocumentFragment();
  for (const prime of data.primes) {
    const row = rows.appendChild(document.createElement('tr'));
    for (const value of [prime.pattern, prime.expression, prime.cover.length > 50
      ? `${prime.cover.length.toLocaleString()} minterms` : prime.cover.slice().sort((a, b) => a - b).join(', '), prime.essential ? 'Yes' : 'No']) {
      row.insertCell().textContent = value;
    }
  }
  if (!data.primes.length) rows.appendChild(document.createElement('tr')).insertCell().textContent = 'No prime implicants.';
  find('primes').replaceChildren(rows);
  showSolution();
  find('empty').hidden = true;
  find('results').hidden = false;
}

function run() {
  stop();
  find('run').disabled = true;
  find('cancel').hidden = false;
  find('results').hidden = true;
  find('empty').hidden = true;
  find('count').textContent = '';
  report('Minimizing…');
  const fail = message => {
    stop();
    find('empty').hidden = false;
    report(message, true);
  };
  try {
    worker = new Worker('solver.js');
    worker.onmessage = ({ data }) => {
      if (data.error) return fail(data.error);
      stop();
      showResults(data.result);
      report('Minimization complete.');
    };
    worker.onerror = () => fail('The solver could not run. Reload the page and try again.');
    timer = setTimeout(() => fail('This function took longer than 15 seconds. Try a smaller circuit.'), 15000);
    worker.postMessage(input.value);
  } catch {
    fail('The solver could not start. Open the site over HTTP or HTTPS.');
  }
}

find('form').addEventListener('submit', event => { event.preventDefault(); run(); });
find('example').addEventListener('click', () => { input.value = example; run(); });
find('cancel').addEventListener('click', () => {
  stop();
  find('empty').hidden = false;
  report('Minimization canceled.');
});
find('file').addEventListener('change', async event => {
  const file = event.target.files[0];
  event.target.value = '';
  if (!file) return;
  try {
    input.value = await file.text();
    run();
  } catch {
    report('Could not read the selected file.', true);
  }
});
solution.addEventListener('change', showSolution);
run();
