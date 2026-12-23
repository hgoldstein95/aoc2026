// What build.js needs to know about a day's Lean file, so that the notes on its page
// cannot fall out of date.

/** Declarations and section headings, in order, without comments and blank lines. */
function parse(source) {
  const lines = source
    .replace(/\/-!([^]*?)-\//g, (_, comment) => `@heading ${comment.trim().split("\n")[0]}`)
    .replace(/\/-[^]*?-\//g, "")
    .replace(/(^|\s)--.*$/gm, "")
    .split("\n").map((line) => line.trimEnd()).filter(Boolean);
  const items = [];
  for (const line of lines) {
    // A declaration starts at the left edge, and goes on until the next line that does.
    if (/^\s|^(termination_by|decreasing_by)\b/.test(line) && items.length) items.at(-1).lines.push(line);
    else items.push({ lines: [line] });
  }
  return items;
}

const DECLARATION = /^(?:@\[[^\]]*\]\s*)?(private )?(?:noncomputable )?(theorem|lemma|def|abbrev|structure|inductive|instance)\b\s*([^\s:({\[]*)/;

/**
 * Lines of specification, solver (with types and parser), and proofs. Theorems and private
 * declarations are proofs. Anything else depends on the heading that it is under, except that
 * the declarations named in `alsoSpec` are part of the specification. Examples do not count.
 */
function countLines(source, alsoSpec = []) {
  const counts = { spec: 0, solver: 0, proofs: 0 };
  const missing = new Set(alsoSpec);
  let section = "";
  for (const { lines } of parse(source)) {
    const heading = lines[0].match(/^@heading (#+) (.*)/);
    if (heading) {
      // A smaller heading (###) is still part of the section around it.
      if (heading[1].length <= 2) section = heading[2];
      continue;
    }
    const declaration = lines[0].match(DECLARATION);
    if (!declaration || /examples/i.test(section)) continue;
    const [, isPrivate, kind, name] = declaration;
    const part = missing.delete(name) ? "spec"
      : isPrivate || kind === "theorem" || kind === "lemma" || /proof|theorem/i.test(section) ? "proofs"
      : /spec/i.test(section) ? "spec" : "solver";
    counts[part] += lines.length;
  }
  if (missing.size) throw new Error(`no declaration named ${[...missing].join(", ")}`);
  return counts;
}

const squash = (text) => text.replace(/\s+/g, " ").trim();

/** Whether `snippet` is a whole definition, or the whole statement of a theorem. */
function isQuotedExactly(source, snippet) {
  const quoted = squash(snippet);
  return parse(source).some(({ lines }) => {
    const declaration = squash(lines.join("\n"));
    return declaration === quoted ||
      (/^theorem /.test(quoted) && declaration.startsWith(`${quoted} := `));
  });
}

module.exports = { countLines, isQuotedExactly };
