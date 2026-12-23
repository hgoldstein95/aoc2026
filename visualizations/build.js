// Build the website into _site/ (at the top of the repository).
//
//   node visualizations/build.js
//
// Every dayNN/ folder with an index.html gets a card on the front page, made from that
// page's <title> and <meta name="description">. Only the files listed here are published:
// for each day, its index.html and its assets/ folder, if it has one.
//
// The notes on each page quote definitions and theorems from AoC/DayNN.lean. The build fails
// if a quote does not match the Lean, and puts the line counts where the page has a
// <!-- lean-lines --> marker.
const fs = require("node:fs");
const path = require("node:path");
const { countLines, isQuotedExactly } = require("./lean.js");

const source = __dirname;
const site = path.join(source, "..", "_site");
const publish = (file) => fs.cpSync(path.join(source, file), path.join(site, file), { recursive: true });

fs.rmSync(site, { recursive: true, force: true });
fs.mkdirSync(site);
publish("fjord");
publish("notes");

const plainText = (html) => html.replace(/<[^>]*>/g, "")
  .replace(/&lt;/g, "<").replace(/&gt;/g, ">").replace(/&amp;/g, "&");

/** Check the page's quotes from Lean, and fill in its line counts. */
function finishNotes(day, page) {
  const file = `AoC/Day${day.slice(3)}.lean`;
  const lean = fs.readFileSync(path.join(source, "..", file), "utf8");
  const quotes = [...page.matchAll(/<div class="fj-code"><pre>([^]*?)<\/pre>/g)].map((quote) => plainText(quote[1]));
  if (!quotes.length) throw new Error(`${day}/index.html does not quote any Lean`);
  for (const quote of quotes) {
    if (!isQuotedExactly(lean, quote)) throw new Error(`${day}/index.html quotes Lean that is not in ${file}:\n${quote}`);
  }
  // The marker can name declarations that are part of the specification, wherever they are.
  const marker = page.match(/<!-- lean-lines(?:: also spec (.*?))? -->/);
  if (!marker) throw new Error(`${day}/index.html has lost its <!-- lean-lines --> marker`);
  const { spec, solver, proofs } = countLines(lean, marker[1]?.split(", "));
  const parts = [["spec", "Specification", spec], ["solver", "Solver and parser", solver], ["proofs", "Proofs", proofs]];
  return page.replace(marker[0], () => `<div>
        <div class="proportions" aria-hidden="true">${parts.map(([part, , lines]) =>
          `<i class="part-${part}" style="--lines: ${lines}"></i>`).join("")}</div>
        <div class="key fj-small"><span>Lines of Lean:</span>${parts.map(([part, name, lines]) =>
          `\n          <span><i class="part-${part}"></i>${name} ${lines.toLocaleString("en-US")}</span>`).join("")}</div>
      </div>`);
}

const days = fs.readdirSync(source)
  .filter((name) => /^day\d\d$/.test(name) && fs.existsSync(path.join(source, name, "index.html")))
  .sort();

const cards = days.map((day) => {
  const page = fs.readFileSync(path.join(source, day, "index.html"), "utf8");
  // Both are already escaped for HTML, so they can be copied as they are.
  const title = page.match(/<title>(.*?)<\/title>/)?.[1];
  const description = page.match(/<meta name="description" content="(.*?)">/)?.[1];
  if (!title || !description) throw new Error(`${day}/index.html needs a <title> and a description`);
  fs.mkdirSync(path.join(site, day));
  fs.writeFileSync(path.join(site, day, "index.html"), finishNotes(day, page));
  if (fs.existsSync(path.join(source, day, "assets"))) publish(`${day}/assets`);
  return `    <div class="fj-card">
      <span class="fj-badge water">Day ${Number(day.slice(3))}</span>
      <h2 class="fj-subheading"><a href="${day}/index.html">${title}</a></h2>
      <p>${description}</p>
    </div>`;
});

const front = fs.readFileSync(path.join(source, "index.html"), "utf8");
const marker = /<!-- days:.*?-->/;
if (!marker.test(front)) throw new Error("index.html has lost its <!-- days: --> marker");
fs.writeFileSync(path.join(site, "index.html"), front.replace(marker, () => cards.join("\n").trimStart()));
console.log(`Built _site/ with ${days.length} visualization(s): ${days.join(", ")}`);
