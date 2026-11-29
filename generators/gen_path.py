# (session 6: parametrized by N; N=8 reproduces gen_eight.py)
# generate isInducedPath_eight / no_eight, by analogy with the receipt's isInducedPath_seven
import sys
N = int(sys.argv[1]) if len(sys.argv) > 1 else 8
WORD = {7: 'seven', 8: 'eight', 9: 'nine', 10: 'ten'}[N]
P = ['p%d' % i for i in range(N)]
adj = [(i, i + 1) for i in range(N - 1)]
nadj = [(i, j) for i in range(N) for j in range(i + 2, N)]
def an(i, j): return 'a%d%d' % (i, j)
def nn(i, j): return 'n%d%d' % (i, j)
L = []
L.append('lemma isInducedPath_%s {%s : α}' % (WORD, ' '.join(P)) if False else 'lemma isInducedPath_' + WORD + ' {%s : α}' % ' '.join(P))
L.append('    ' + ' '.join('(%s : G.Adj %s %s)' % (an(i, j), P[i], P[j]) for i, j in adj))
for k in range(0, len(nadj), 4):
    L.append('    ' + ' '.join('(%s : ¬ G.Adj %s %s)' % (nn(i, j), P[i], P[j]) for i, j in nadj[k:k + 4]))
L.append('    : G.isInducedPath [%s] := by' % ', '.join(P))
dn = []
for i in range(N):
    for j in range(i + 1, N):
        d = 'd%d%d' % (i, j)
        dn.append(d)
        if j == i + 1:
            L.append('  have %s : %s ≠ %s := G.ne_of_adj %s' % (d, P[i], P[j], an(i, j)))
            continue
        done = False
        # neighbour k of j with |k-i|>=2 : p_i = p_j -> Adj p_k p_i contradicts nonadj
        for k in (j + 1, j - 1):
            if 0 <= k < N and abs(k - i) >= 2:
                a = an(min(j, k), max(j, k))
                # after rw [h] (p_i -> p_j) in the nonadj fact about (i,k): becomes about (j,k)
                n_ = nn(min(i, k), max(i, k))
                # nonadj fact orientation: (min(i,k), max(i,k)); after rewriting p_i := p_j
                if i < k:
                    # n_ : ¬ Adj p_i p_k  -> ¬ Adj p_j p_k ; adjacency needed Adj p_j p_k
                    need = a if j < k else '(%s).symm' % a
                else:
                    # n_ : ¬ Adj p_k p_i -> ¬ Adj p_k p_j ; need Adj p_k p_j
                    need = a if k < j else '(%s).symm' % a
                L.append('  have %s : %s ≠ %s := by intro h; rw [h] at %s; exact %s %s' % (d, P[i], P[j], n_, n_, need))
                done = True
                break
        if not done:
            for k in (i - 1, i + 1):
                if 0 <= k < N and abs(k - j) >= 2 and k != j:
                    a = an(min(i, k), max(i, k))
                    n_ = nn(min(j, k), max(j, k))
                    # rw [h] at a: replaces p_i by p_j in the adjacency fact about (k, i)
                    if k < i:
                        # a : Adj p_k p_i -> Adj p_k p_j ; n_ is about (k, j) with k < j
                        L.append('  have %s : %s ≠ %s := by intro h; rw [h] at %s; exact %s %s' % (d, P[i], P[j], a, n_, a))
                    else:
                        # a : Adj p_i p_k -> Adj p_j p_k ; n_ about (min(j,k), max)
                        arg = a if j < k else '%s.symm' % a
                        L.append('  have %s : %s ≠ %s := by intro h; rw [h] at %s; exact %s %s' % (d, P[i], P[j], a, n_, arg))
                    done = True
                    break
        assert done, (i, j)
sym = []
for i, j in nadj:
    s = 'm%d%d' % (j, i)
    L.append('  have %s : ¬ G.Adj %s %s := fun h => %s h.symm' % (s, P[j], P[i], nn(i, j)))
    sym.append(s)
L.append('  refine ⟨?_, ?_⟩')
L.append('  · simp [%s]' % ', '.join(dn))
L.append('  · intro i j')
L.append('    fin_cases i <;> fin_cases j <;>')
facts = [an(i, j) for i, j in adj] + ['%s.symm' % an(i, j) for i, j in adj] + [nn(i, j) for i, j in nadj] + sym
L.append('      simp [%s]' % ', '.join(facts))
L.append('')
L.append('lemma no_' + WORD + ' (hP : path G ≤ %d) {%s : α}' % (N - 1, ' '.join(P)))
L.append('    (hp : G.isInducedPath [%s]) : False := by' % ', '.join(P))
L.append('  have := length_le_path_of_isInducedPath G _ hp')
L.append('  simp at this')
L.append('  omega')
print('\n'.join(L))
