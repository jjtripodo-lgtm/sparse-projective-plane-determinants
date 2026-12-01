#!/usr/bin/env python3
"""Check that the Lean sources under SparseComponent/ are the mechanical port
of the frozen version-1.0.0 sources, plus the three listed proof-script edits.

The frozen sources are read from git history (commit FROZEN, directory
companion/SparseComponent). The port of a file is:

  1. a `module` header;
  2. every `import` in the header turned into `public import`;
  3. `@[expose] public section` and the compatibility option
     `set_option backward.isDefEq.respectTransparency false` after the header;
  4. the body unchanged, except for the edits in EDITS below.

This is a source comparison only. It does not run Lean.
"""
import pathlib
import subprocess
import sys

FROZEN = '4b6c73baa4fb6afdaac83d114cea82987a39c6ec'
OPTION = 'set_option backward.isDefEq.respectTransparency false'
# (file, old text, new text): the only changes to proof scripts.
EDITS = [
    ('SparseComponent/MatchingBlocks.lean',
     'module\n\npublic import',
     'module\n\npublic import Mathlib.Algebra.Order.BigOperators.Ring.Finset\npublic import'),
    ('SparseComponent/TotalOnes/FanoEquality.lean',
     '    refine ⟨?_, fun j _ k _ => hg j k⟩\n',
     '    refine ⟨?_, fun j _ k _ => by convert hg j k⟩\n'),
    ('SparseComponent/TotalOnes/FanoEquality.lean',
     '  norm_num [Fintype.card_coe, (hF.blocks C hC).1] at he\n  exact_mod_cast he\n',
     '  norm_num [Fintype.card_coe, (hF.blocks C hC).1] at he\n'
     "  have he' : |@Matrix.det C (fun a b => LinearOrder.toDecidableEq a b) _ ℤ _ B| = 24 := by\n"
     '    exact_mod_cast he\n'
     "  convert he'\n"),
]


def port(text):
    lines = text.split('\n')
    last = max(k for k, line in enumerate(lines) if line.startswith('import '))
    head, rest = lines[:last + 1], lines[last + 1:]
    if not all(line.startswith('import ') or not line.strip() for line in head):
        raise ValueError('unexpected text before the last import')
    head = ['public ' + line if line.startswith('import ') else line for line in head]
    return ('module\n\n' + '\n'.join(head) + '\n\n@[expose] public section\n\n'
            + OPTION + '\n' + '\n'.join(rest))


def main():
    root = pathlib.Path(__file__).resolve().parents[1]
    listing = subprocess.run(
        ['git', '-C', str(root), 'ls-tree', '-r', '--name-only', FROZEN, 'companion/SparseComponent'],
        capture_output=True, text=True, check=True).stdout.split()
    frozen = {p[len('companion/'):] for p in listing if p.endswith('.lean')}
    current = {str(p.relative_to(root)) for p in (root / 'SparseComponent').rglob('*.lean')}
    errors = []
    if frozen != current:
        errors.append('file sets differ: ' + ', '.join(sorted(frozen ^ current)))
    used = set()
    for rel in sorted(frozen & current):
        old = subprocess.run(['git', '-C', str(root), 'show', f'{FROZEN}:companion/{rel}'],
                             capture_output=True, text=True, check=True).stdout
        expected = port(old)
        for k, (path, before, after) in enumerate(EDITS):
            if path == rel:
                if expected.count(before) != 1:
                    errors.append(f'edit {k} does not apply exactly once: {rel}')
                expected = expected.replace(before, after, 1)
                used.add(k)
        if expected != (root / rel).read_text():
            errors.append('not the mechanical port: ' + rel)
    if used != set(range(len(EDITS))):
        errors.append('unused edit entries')
    print(f'checked {len(frozen & current)} files against {FROZEN[:12]}; '
          f'{len(EDITS)} listed edits; {"FAIL" if errors else "PASS_PORT_IS_MECHANICAL"}')
    for e in errors:
        print('  ' + e)
    return 1 if errors else 0


if __name__ == '__main__':
    sys.exit(main())
