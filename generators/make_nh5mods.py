"""Session 6: split the session-6 receipt into separately compiled files (bounded memory).
LeanHuntNH5/Base.lean   = session-5 receipt with nh4_local replaced by nh4_prop.part, plus the 9-path lemma
LeanHuntNH5/PartNN.lean = consecutive blocks of nh5_prop.part (children before parents), chained imports
C133Week8.lean          = imports the last part; threshold-5 hub count, NH5 wrapper, final theorems, #print axioms
"""
import os, sys
W = os.path.expanduser('~/lean-hunt/work')
SRC = os.path.join(W, 'nh5mod', 'LeanHuntNH5')
os.makedirs(SRC, exist_ok=True)
CHUNK = int(sys.argv[1]) if len(sys.argv) > 1 else 70000
w7 = open(os.path.join(W, 'C133Week7.lean')).read().split('\n')
assert w7[3197] == 'set_option maxHeartbeats 0 in'       # line 3198
assert w7[92330] == 'end NHLocal'                         # line 92331
assert w7[92518] == 'end LeanHuntSmall'                   # line 92519
rd = lambda f: open(os.path.join(W, f)).read()
base = '\n'.join(w7[:3197]) + '\nset_option linter.unusedVariables false\n\n' + rd('nh4_prop.part') + '\n' + \
    '\n'.join(w7[92330:92518]) + '\n\nsection NHLocal5\n\nvariable {G : SimpleGraph α}\n\n' + \
    'set_option linter.unusedVariables false\n\n' + rd('nine.lean.part') + '\nend NHLocal5\n\nend LeanHuntSmall\n'
open(os.path.join(SRC, 'Base.lean'), 'w').write(base)

HEAD = '''import %s

open SimpleGraph

namespace LeanHuntSmall

variable {α : Type*} [Fintype α] [DecidableEq α]
set_option linter.unusedSectionVars false

section NHLocal5

variable {G : SimpleGraph α}

set_option linter.unusedVariables false

'''
TAIL = '\nend NHLocal5\n\nend LeanHuntSmall\n'
lines = rd('nh5_prop.part').split('\n')
blocks = []; cur = []
for ln in lines:
    if ln == 'set_option maxHeartbeats 0 in' and cur:
        blocks.append(cur); cur = []
    cur.append(ln)
if cur: blocks.append(cur)
parts = []; acc = []; n = 0
for b in blocks:
    acc.append(b); n += len(b)
    if n >= CHUNK:
        parts.append(acc); acc = []; n = 0
if acc: parts.append(acc)
prev = 'LeanHuntNH5.Base'
names = []
for i, p in enumerate(parts, 1):
    nm = 'Part%02d' % i
    txt = HEAD % prev + '\n'.join('\n'.join(b) for b in p) + TAIL
    open(os.path.join(SRC, nm + '.lean'), 'w').write(txt)
    names.append((nm, sum(len(b) for b in p)))
    prev = 'LeanHuntNH5.' + nm
prints = [l for l in w7[92519:] if l.startswith('#print axioms')]
new = ['isInducedPath_nine', 'nh5_local', 'NH5', 'sum_R2_of_NH5', 'sum_le_six_mul_of_NH5', 'l_le_six_of_NH5',
       'sum_le_six_mul_of_noP9', 'conjecture133_of_radius_two_l_le_seven', 'conjecture133_of_known_s6']
fin = '''import %s

/-!
Lean week hunt, session 6 (2026-11-28). Receipt for the whole week: everything from the session-5
receipt (C133Week7.lean; its monolithic nh4_local is replaced by a C4-propagated, split proof of the same
statement), NH(5) (machine-generated case analysis in LeanHuntNH5/Part*.lean), and WOWII 133 at radius 2
for every l(G) <= 7. Build order: Base, Part01.., then this file (see work/build_nh5mods.sh).
-/

open SimpleGraph

namespace LeanHuntSmall

variable {α : Type*} [Fintype α] [DecidableEq α]
set_option linter.unusedSectionVars false

''' % prev + rd('HubCount5.part.lean') + '''
section NH5Sec

variable {G : SimpleGraph α} [DecidableRel G.Adj]

''' + rd('nh5_wrap.part') + rd('Week8Tail.part.lean') + '\nend LeanHuntSmall\n\n' + '\n'.join(prints) + '\n' + \
    '\n'.join('#print axioms LeanHuntSmall.%s' % t for t in new) + '\n'
open(os.path.join(W, 'C133Week8.lean'), 'w').write(fin)
print('base lines', base.count('\n'))
for nm, k in names: print(nm, k)
print('final', fin.count('\n'), 'prints', fin.count('#print axioms'))
