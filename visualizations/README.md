# Visualizations

A static website, published to GitHub Pages by `.github/workflows/pages.yml` whenever
`visualizations/` changes on `main`. Build it into `_site/` and look at it with:

```bash
node visualizations/build.js && python3 -m http.server -d _site
```

- `index.html`: the front page. The build adds a card for each day.
- `fjord/`: the Fjord design system. `tokens.css`, `bundle.css` and `fonts/` are copies, so
  change them in Fjord and copy them again. The fonts are under the SIL Open Font License.
- `dayNN/index.html`: a visualization. Its `<title>` and `<meta name="description">` become
  its card. Other files are only published if they are in `dayNN/assets/`.

Every push to `main` and every pull request runs the tests below, with a fixed seed
(`.github/workflows/check.yml`). Add a new page's test there too.

The website is public, so never put puzzle inputs or puzzle text in a page.

## Day 8

Choose a built-in seed, make a random one, or upload an `input.txt`, which stays in the
browser. Part 1 only animates strings of up to 5,000 letters, and Part 2 only draws
passwords of up to 40 letters.

The page has its own JavaScript solver, which returns where every letter was copied from.
It is tested against the verified Lean, not verified itself:

```bash
node visualizations/day08/test.js
```

Options: `--runs 1500`, `--seed 1` (to repeat a run), and `--file inputs/day08.txt` (to
check that input instead of random ones). The page's own seeds are always checked.

For every input, `day08/Check.lean` runs the definitions from `AoC/Day08.lean`. The two
programs must agree on whether the input is valid, on both passwords, on the string after
every step, and on every position that a letter passes through on its way back to the seed.

Not covered: the drawing code, and inputs that nobody has tested.

## Day 10

Choose a built-in map, make a random one, or upload an `input.txt`, which stays in the
browser.

The page has its own JavaScript solver, which returns every step instead of only a count.
It is tested against the verified Lean, not verified itself:

```bash
node visualizations/day10/test.js
```

Options: `--runs 1500`, `--seed 1` (to repeat a run), and `--file inputs/day10.txt` (to
check the maps in a file instead of random ones). The page's own maps are always checked.

For every map, `day10/Check.lean` replays the JavaScript plan using the definitions from
the spec in `AoC/Day10.lean`, and the test compares its length with `fewestInstructions` or
`fewestBroadcasts`. Those counts are proved minimal, so a plan that passes is optimal.
The two programs must also agree on which maps are impossible.

Not covered: the drawing code, and maps that nobody has tested.
