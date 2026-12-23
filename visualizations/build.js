// Build the website into _site/ (at the top of the repository).
//
//   node visualizations/build.js
//
// Every dayNN/ folder with an index.html gets a card on the front page, made from that
// page's <title> and <meta name="description">. Only the files listed here are published:
// for each day, its index.html and its assets/ folder, if it has one.
const fs = require("node:fs");
const path = require("node:path");

const source = __dirname;
const site = path.join(source, "..", "_site");
const publish = (file) => fs.cpSync(path.join(source, file), path.join(site, file), { recursive: true });

fs.rmSync(site, { recursive: true, force: true });
fs.mkdirSync(site);
publish("fjord");

const days = fs.readdirSync(source)
  .filter((name) => /^day\d\d$/.test(name) && fs.existsSync(path.join(source, name, "index.html")))
  .sort();

const cards = days.map((day) => {
  const page = fs.readFileSync(path.join(source, day, "index.html"), "utf8");
  // Both are already escaped for HTML, so they can be copied as they are.
  const title = page.match(/<title>(.*?)<\/title>/)?.[1];
  const description = page.match(/<meta name="description" content="(.*?)">/)?.[1];
  if (!title || !description) throw new Error(`${day}/index.html needs a <title> and a description`);
  publish(`${day}/index.html`);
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
