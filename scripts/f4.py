#!/usr/bin/env python3
"""Check F4 of spec 06.6 on the problem files.

An answer of kind K3 must be a closed form. It must not repeat the sum or the product of the exercise, and it must not refer to the statement. This script reads the body of each `def answer` in TAOCP/Problems and fails if the body has one of the forbidden tokens. A person still reads each answer: the script only finds the plain leaks.
"""
import pathlib
import re
import sys

FORBIDDEN = ["∑", "∏", "Finset.", "finsum", "finprod", "List.", ".sum", ".prod", "statement", "Classical.choose", "sorry"]
START = re.compile(r"^(noncomputable\s+)?def\s+answer\b")
END = re.compile(r"^(theorem|lemma|def|noncomputable|abbrev|structure|inductive|instance|namespace|end|/--|@\[)\b")


def bodies(text):
    lines = text.splitlines()
    i = 0
    while i < len(lines):
        if START.match(lines[i].strip()) and not lines[i].startswith(" "):
            body = [lines[i]]
            j = i + 1
            while j < len(lines) and lines[j].strip() and not END.match(lines[j]):
                body.append(lines[j])
                j += 1
            yield i + 1, "\n".join(body)
            i = j
        else:
            i += 1


def main():
    bad = 0
    count = 0
    for path in sorted(pathlib.Path("TAOCP/Problems").rglob("*.lean")):
        text = path.read_text(encoding="utf-8")
        for line, body in bodies(text):
            count += 1
            code = re.sub(r"--.*", "", body)
            for token in FORBIDDEN:
                if token in code:
                    print(f"{path}:{line}: the answer has `{token}`; write a closed form (spec 06.6, F4)")
                    bad += 1
    print(f"f4: {count} answers read, {bad} problems")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
