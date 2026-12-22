#!/usr/bin/env python3
"""Fetch puzzles from Advent of Code and submit answers, using `aoc-cli`.

  scripts/aoc.py fetch DAY         save the input and add the puzzle text to the notes
  scripts/aoc.py submit DAY PART   run our solution, then submit its answer

`aoc-cli` reads your session cookie from ~/.adventofcode.session. This script
never reads it. Fetching skips anything already saved and never changes text
that is already in the notes.
"""

import argparse
import re
import shutil
import subprocess
import sys
import tempfile
import textwrap
from pathlib import Path

YEAR = 2026
ROOT = Path(__file__).resolve().parent.parent
WIDTH = 100

PART_TITLE = re.compile(r"^--- (Day \d+: .*|Part Two) ---$")
# The first line after each part's text that belongs to the page, not the puzzle.
PART_END = re.compile(
    r"^(Your puzzle answer was|Answer:|To begin, get your puzzle input|To play, please identify|Although it hasn't changed"
    r"|Both parts of this puzzle|At this point, you should return to your|You can also \[Share)"
)


def aoc(*args):
    exe = shutil.which("aoc") or str(Path.home() / ".cargo/bin/aoc")
    if not Path(exe).exists():
        sys.exit("aoc-cli is not installed. Run: cargo install aoc-cli --locked")
    if subprocess.run([exe, "--year", str(YEAR), *args]).returncode != 0:
        sys.exit("aoc-cli failed (see above).")


def clean(line):
    """Drop links, Markdown escapes, and emphasis inside `code` spans."""
    pieces = re.split(r"(`[^`]*`)", line)
    for i in range(0, len(pieces), 2):
        pieces[i] = re.sub(r"\\([^\w\s])", r"\1", pieces[i])
    for i in range(1, len(pieces), 2):
        pieces[i] = re.sub(r"^`\*(.+)\*`$", r"`\1`", pieces[i])  # emphasized code
    return re.sub(r"\[([^\]]*)\]\([^)]*\)", r"\1", "".join(pieces))


def quote_parts(markdown):
    """Turn a downloaded page into one block-quoted string per puzzle part."""
    parts, active, code = [], False, None
    for raw in markdown.splitlines():
        if code is not None:
            if raw.strip() == "```":
                if active:
                    parts[-1].append("```\n" + "\n".join(code).strip("\n") + "\n```")
                code = None
            else:
                code.append(raw)
            continue
        if raw.strip() == "```":
            code = []
            continue
        line = clean(raw).strip()
        if PART_TITLE.match(line):
            parts.append([])
            active = True
        elif PART_END.match(line):
            active = False
        elif active and line and not re.fullmatch(r"-{3,}", line):
            item = re.match(r"\* (.*)", line)
            block = textwrap.fill(
                item[1] if item else line,
                WIDTH,
                initial_indent="> - " if item else "> ",
                subsequent_indent=">   " if item else "> ",
                break_long_words=False,
                break_on_hyphens=False,
            )
            if item and parts[-1] and parts[-1][-1].startswith("> - "):
                parts[-1][-1] += "\n" + block
            else:
                parts[-1].append(block)
    return ["\n\n".join(p) for p in parts]


def add_to_notes(notes, parts):
    """Append the parts the notes do not have yet. Returns what was added."""
    text = notes.read_text() if notes.exists() else ""
    added = []
    if not text.strip():
        text = parts[0] + "\n"
        added.append("Part 1")
    if len(parts) > 1 and not has_part_two(text):
        text = text.rstrip("\n") + "\n\nPart 2:\n\n" + parts[1] + "\n"
        added.append("Part 2")
    if added:
        notes.parent.mkdir(exist_ok=True)
        notes.write_text(text)
    return added


def has_part_two(text):
    return re.search(r"^Part 2:", text, re.M) is not None


def fetch(day):
    puzzle_input = ROOT / f"inputs/day{day:02}.txt"
    notes = ROOT / f"notes/day{day:02}.md"
    need_input = not puzzle_input.exists()
    need_text = not (notes.exists() and has_part_two(notes.read_text()))
    if not (need_input or need_text):
        print(f"Day {day}: the input and both parts are already saved.")
        return
    with tempfile.TemporaryDirectory() as tmp:
        page = Path(tmp) / "puzzle.md"
        args = ["--day", str(day), "--input-file", str(puzzle_input), "--puzzle-file", str(page)]
        if not need_input:
            args.append("--puzzle-only")
        elif not need_text:
            args.append("--input-only")
        aoc("download", *args)
        if need_text:
            parts = quote_parts(page.read_text())
            if not parts:
                sys.exit("Could not find the puzzle text on the page. The notes are unchanged.")
            added = add_to_notes(notes, parts)
            print(f"Added to {notes.relative_to(ROOT)}: {', '.join(added) or 'nothing new'}")


def submit(day, part, yes):
    run = subprocess.run(
        ["lake", "exe", "aoc", str(day), str(part)], cwd=ROOT, capture_output=True, text=True
    )
    found = re.search(rf"^Day {day} part {part}: (.+)$", run.stdout, re.M)
    if run.returncode != 0 or not found:
        sys.exit(f"Our solution gave no answer:\n{run.stdout}{run.stderr}")
    answer = found[1]
    print(f"Day {day} part {part}: {answer}")
    if not yes and input("Submit this answer? [y/N] ").strip().lower() != "y":
        sys.exit("Not submitted.")
    aoc("submit", "--day", str(day), str(part), answer)


def main():
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    commands = parser.add_subparsers(dest="command", required=True)
    p = commands.add_parser("fetch")
    p.add_argument("day", type=int)
    p = commands.add_parser("submit")
    p.add_argument("day", type=int)
    p.add_argument("part", type=int, choices=[1, 2])
    p.add_argument("--yes", action="store_true", help="submit without asking")
    args = parser.parse_args()
    if args.command == "fetch":
        fetch(args.day)
    else:
        submit(args.day, args.part, args.yes)


if __name__ == "__main__":
    main()
