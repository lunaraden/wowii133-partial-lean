"""Session 6 split emitter (from nh_lazyK.py): every SPLIT levels the subtree becomes its own lemma whose
hypotheses are the current facts (renamed F_i / Q_i); the call site passes the terms.
Session 6 (parametrized copy of nh_lazy.py; K cross nbrs per hub, induced path of PL vertices):
Session 5: lazy DPLL for NH(4) over 21 named vertices, with name merging, plus Lean emission.
Names: c, x1, x2, pa0..pa3, pb0..pb3 (parent names, L1), w1, w2, a0..a3, b0..b3 (L2).
Root facts (all provable from the hypotheses of NH(4) in a C4-free graph at a centre c):
  c ~ every L1 name; ¬ c ~ every L2 name; u ~ par(u); w1 ~ a_i; w2 ~ b_j; ¬ w1 ~ w2;
  ¬ pa_i ~ a_k (i != k); ¬ pb_j ~ b_l (j != l); ¬ x1 ~ a_i; ¬ x2 ~ b_j; ¬ pa_i ~ w1; ¬ pb_j ~ w2;
  u != c for L2 u; a_i != a_k; b_j != b_l; w1 != w2.
Branches: adjacency of two classes; deciding (L1 y) ~ (L2 u) with y != par(u) merges y into par(u)'s
class (unique parent, Lean: obtain rfl := same_par ...), or closes by C4 if y, par(u) are known
distinct. Equality of two classes is branched only when a C4 needs a distinctness that is not derivable.
Leaves: forced induced P8 (isInducedPath_eight derives distinctness itself), C4 with derivable
distinctness, or a fact conflict after a merge."""
import sys, itertools, os
K = int(os.environ.get('NHK', '4')); PL = int(os.environ.get('NHPL', '8'))
sys.setrecursionlimit(100000)
EMIT = os.environ.get('NHEMIT', '0') == '1'
SPLIT = int(os.environ.get('NHSPLIT', '14'))
PROP = os.environ.get('NHPROP', '0') == '1'
PCNT = [0]
WORD = {7: 'seven', 8: 'eight', 9: 'nine', 10: 'ten'}[PL]
LEMMAS = []
LID = [0]

NAMES = ['c', 'x1', 'x2'] + ['pa%d' % i for i in range(K)] + ['pb%d' % i for i in range(K)] + \
        ['w1', 'w2'] + ['a%d' % i for i in range(K)] + ['b%d' % i for i in range(K)]
IDX = {s: i for i, s in enumerate(NAMES)}
n = len(NAMES)
KIND = {}
for s in NAMES:
    KIND[IDX[s]] = 'c' if s == 'c' else ('L1' if s[0] in 'xp' else 'L2')
PAR = {IDX['w1']: IDX['x1'], IDX['w2']: IDX['x2']}
for i in range(K):
    PAR[IDX['a%d' % i]] = IDX['pa%d' % i]; PAR[IDX['b%d' % i]] = IDX['pb%d' % i]

ROOT = []   # (hypname, kind, x, y)  kind in {'adj','nadj','ne'}
def rf(h, k, x, y): ROOT.append((h, k, IDX[x], IDX[y]))
for s in NAMES:
    if KIND[IDX[s]] == 'L1': rf('hc_' + s, 'adj', 'c', s)
    if KIND[IDX[s]] == 'L2':
        rf('hn_' + s, 'nadj', 'c', s)
        rf('hp_' + s, 'adj', NAMES[PAR[IDX[s]]], s)
        rf('hne_' + s, 'ne', s, 'c')
for i in range(K):
    rf('hwa%d' % i, 'adj', 'w1', 'a%d' % i); rf('hwb%d' % i, 'adj', 'w2', 'b%d' % i)
    rf('hxa%d' % i, 'nadj', 'x1', 'a%d' % i); rf('hxb%d' % i, 'nadj', 'x2', 'b%d' % i)
    rf('hpw%d' % i, 'nadj', 'pa%d' % i, 'w1'); rf('hqw%d' % i, 'nadj', 'pb%d' % i, 'w2')
    for k in range(K):
        if k != i:
            rf('hpa%d%d' % (i, k), 'nadj', 'pa%d' % i, 'a%d' % k)
            rf('hpb%d%d' % (i, k), 'nadj', 'pb%d' % i, 'b%d' % k)
            if i < k:
                rf('hda%d%d' % (i, k), 'ne', 'a%d' % i, 'a%d' % k)
                rf('hdb%d%d' % (i, k), 'ne', 'b%d' % i, 'b%d' % k)
rf('hww', 'nadj', 'w1', 'w2')
rf('hdw', 'ne', 'w1', 'w2')

class St:
    def __init__(self):
        self.rep = list(range(n))
        self.facts = {}   # frozenset({u,v}) of reps -> (val, term, (x, y)) term proves Adj x y / ¬Adj x y
        self.ne = {}      # frozenset({u,v}) -> (term, (x, y)) term proves x ≠ y
    def copy(self):
        s = St.__new__(St); s.rep = self.rep[:]; s.facts = dict(self.facts); s.ne = dict(self.ne); return s
    def find(self, x):
        while self.rep[x] != x: x = self.rep[x]
        return x
    def classes(self): return sorted({self.find(x) for x in range(n)})
    def kind(self, x): return KIND[x]
    def get(self, u, v):
        f = self.facts.get(frozenset((u, v)))
        return None if f is None else f[0]
    def par(self, u): return self.find(PAR[u])

def init_state():
    s = St()
    for (h, k, x, y) in ROOT:
        if k == 'adj': s.facts[frozenset((x, y))] = (1, h, (x, y))
        elif k == 'nadj': s.facts[frozenset((x, y))] = (0, h, (x, y))
        else: s.ne[frozenset((x, y))] = (h, (x, y))
    return s

def adj_term(s, x, y):
    f = s.facts[frozenset((x, y))]; assert f[0] == 1
    return f[1] if f[2] == (x, y) else '(%s).symm' % f[1]
def nadj_term(s, x, y):
    f = s.facts[frozenset((x, y))]; assert f[0] == 0
    return f[1] if f[2] == (x, y) else '(fun hh => %s hh.symm)' % f[1]

def ne_term(s, x, y):
    """proof of x ≠ y or None"""
    e = s.ne.get(frozenset((x, y)))
    if e is not None:
        return e[0] if e[1] == (x, y) else '(Ne.symm %s)' % e[0]
    for z in s.classes():
        if z in (x, y): continue
        fx, fy = s.get(x, z), s.get(y, z)
        if fx == 1 and fy == 0:
            return '(ne_of_adj_nadj %s %s)' % (adj_term(s, x, z), nadj_term(s, y, z))
        if fx == 0 and fy == 1:
            return '(Ne.symm (ne_of_adj_nadj %s %s))' % (adj_term(s, y, z), nadj_term(s, x, z))
    if KIND[x] != KIND[y] and 'c' not in (KIND[x], KIND[y]):
        pass
    return None

def merge(s, keep, gone, out, pad):
    """keep, gone are reps; Lean has already substituted gone := keep. Re-key facts; detect conflicts.
    Returns 'closed' if a conflict closed the branch (lines appended to out), else None."""
    s.rep[gone] = keep
    newf = {}
    for key, (val, term, (x, y)) in s.facts.items():
        a, b = [s.find(t) for t in key] if len(key) == 2 else (s.find(next(iter(key))),) * 2
        x2, y2 = s.find(x), s.find(y)
        if x2 == y2:
            if val == 1:  # Adj x x impossible: close
                out.append(pad + 'exact G.irrefl %s' % term)
                return 'closed'
            continue
        k2 = frozenset((x2, y2))
        if k2 in newf:
            v0, t0, o0 = newf[k2]
            if v0 != val:
                # conflict: one adj, one nadj
                pos = (t0, o0) if v0 == 1 else (term, (x2, y2))
                neg = (term, (x2, y2)) if v0 == 1 else (t0, o0)
                pt = pos[0] if pos[1] == neg[1] else '(%s).symm' % pos[0]
                out.append(pad + 'exact %s %s' % (neg[0], pt))
                return 'closed'
            continue
        newf[k2] = (val, term, (x2, y2))
    s.facts = newf
    newn = {}
    for key, (term, (x, y)) in s.ne.items():
        x2, y2 = s.find(x), s.find(y)
        if x2 == y2:
            out.append(pad + 'exact %s rfl' % term)
            return 'closed'
        newn[frozenset((x2, y2))] = (term, (x2, y2))
    s.ne = newn
    return None

def find_c4(s):
    cl = s.classes()
    N = {u: set() for u in cl}
    for key, (val, _, _) in s.facts.items():
        if val == 1:
            u, v = tuple(key); N[u].add(v); N[v].add(u)
    pending = None
    for u, v in itertools.combinations(cl, 2):
        cm = sorted(N[u] & N[v])
        if len(cm) < 2: continue
        for t1, t2 in itertools.combinations(cm, 2):
            n1, n2 = ne_term(s, u, v), ne_term(s, t1, t2)
            if n1 and n2:
                return ('c4', (u, t1, v, t2, n1, n2))
            if pending is None:
                pending = (u, v) if not n1 else (t1, t2)
    return ('need', pending) if pending else None

def forced_p8(s):
    cl = s.classes()
    N = {u: [] for u in cl}
    for key, (val, _, _) in s.facts.items():
        if val == 1:
            u, v = tuple(key); N[u].append(v); N[v].append(u)
    def ext(path, pset):
        if len(path) == PL: return list(path)
        last = path[-1]
        for v in N[last]:
            if v in pset: continue
            if any(s.get(u, v) != 0 for u in path[:-1]): continue
            path.append(v); pset.add(v)
            r = ext(path, pset)
            if r: return r
            path.pop(); pset.discard(v)
        return None
    for st in cl:
        r = ext([st], {st})
        if r: return r
    return None

def best_branch(s):
    cl = s.classes()
    N = {u: [] for u in cl}
    for key, (val, _, _) in s.facts.items():
        if val == 1:
            u, v = tuple(key); N[u].append(v); N[v].append(u)
    best = [None, 99]
    def ext(path, pset, und):
        if und >= best[1]: return
        if len(path) == PL: best[0] = list(path); best[1] = und; return
        last = path[-1]
        for v in N[last]:
            if v in pset: continue
            add = 0; ok = True
            for u in path[:-1]:
                r = s.get(u, v)
                if r == 1: ok = False; break
                if r is None: add += 1
            if not ok: continue
            path.append(v); pset.add(v); ext(path, pset, und + add); path.pop(); pset.discard(v)
    for st in cl: ext([st], {st}, 0)
    if best[0] is None: return None
    p = best[0]
    for i in range(PL):
        for j in range(i + 2, PL):
            if s.get(p[i], p[j]) is None: return (p[i], p[j])
    return None

def any_undecided(s):
    cl = s.classes()
    for u, v in itertools.combinations(cl, 2):
        if 'c' in (KIND[u], KIND[v]): continue
        if s.get(u, v) is None: return (u, v)
    return None

class _Null(list):
    def append(self, x): pass
    def extend(self, x): pass

STATS = dict(nodes=0, p8=0, c4=0, conflict=0, merge=0, eqbr=0)
CNT = [0]


def propagate(s, out, pad):
    """C4 unit propagation: an undecided pair (u, v) whose edge would close a 4-cycle u-v-x-y with
    derivable diagonals u != x, v != y is set non-adjacent (one `have` line). Iterates to fixpoint."""
    changed = True; added = 0
    while changed:
        changed = False
        cl = s.classes()
        N = {u: set() for u in cl}
        for key, (val, _, _) in s.facts.items():
            if val == 1:
                a, b = tuple(key); N[a].add(b); N[b].add(a)
        for u, v in itertools.combinations(cl, 2):
            if s.get(u, v) is not None: continue
            done = False
            for x in sorted(N[v]):
                if x == u or done: continue
                for y in sorted(N[x] & N[u]):
                    if y == v or y == x: continue
                    n1 = ne_term(s, u, x); n2 = ne_term(s, v, y)
                    if n1 and n2:
                        PCNT[0] += 1; h = 'q%d' % PCNT[0]
                        out.append(pad + 'have %s : ¬ G.Adj %s %s := fun hh => c4_contra hC4 hh %s %s %s %s %s' % (
                            h, NAMES[u], NAMES[v], adj_term(s, v, x), adj_term(s, x, y), adj_term(s, y, u), n1, n2))
                        s.facts[frozenset((u, v))] = (0, h, (u, v))
                        changed = True; done = True; added += 1
                        break
    return added

def split_here(s, ind, out, depth):
    LID[0] += 1; name = 'nh%d_s%d' % (K, LID[0])
    pad = '  ' * ind
    s2 = s.copy()
    hyps = []; args = []; newf = {}; newn = {}
    fk = sorted(s.facts.items(), key=lambda kv: tuple(sorted(kv[0])))
    for i, (key, (val, term, (x, y))) in enumerate(fk):
        hn = 'F%d' % i
        hyps.append(('(%s : G.Adj %s %s)' if val == 1 else '(%s : ¬ G.Adj %s %s)') % (hn, NAMES[x], NAMES[y]))
        args.append(term if term.startswith('(') or ' ' not in term else '(%s)' % term)
        newf[key] = (val, hn, (x, y))
    nk = sorted(s.ne.items(), key=lambda kv: tuple(sorted(kv[0])))
    for i, (key, (term, (x, y))) in enumerate(nk):
        hn = 'Q%d' % i
        hyps.append('(%s : %s ≠ %s)' % (hn, NAMES[x], NAMES[y]))
        args.append(term if term.startswith('(') or ' ' not in term else '(%s)' % term)
        newn[key] = (hn, (x, y))
    s2.facts = newf; s2.ne = newn
    body = []
    solve(s2, 1, body, depth, nosplit=True)
    # keep only the hypotheses the body mentions; class variables are explicit (names match the call site)
    import re
    txt = '\n'.join(body)
    used = set(re.findall(r'(?<![A-Za-z0-9_])([FQ]\d+)(?![A-Za-z0-9_])', txt))
    keep = [(hyp, arg) for hyp, arg in zip(hyps, args) if hyp[1:].split(' ', 1)[0] in used]
    cls = [NAMES[r] for r in s.classes()]
    lem = ['set_option maxHeartbeats 0 in', 'set_option maxRecDepth 100000 in',
           'lemma %s (hC4 : ¬ HasC4 G) (hP : path G ≤ %d) (%s : α)' % (name, PL - 1, ' '.join(cls))]
    for k in range(0, len(keep), 4):
        lem.append('    ' + ' '.join(h for h, _ in keep[k:k + 4]))
    lem.append('    : False := by')
    lem.extend(body)
    LEMMAS.append('\n'.join(lem))
    out.append(pad + 'exact %s hC4 hP %s' % (name, ' '.join(cls)))
    ka = [a for _, a in keep]
    for k in range(0, len(ka), 6):
        out.append(pad + '  ' + ' '.join(ka[k:k + 6]))

def solve(s, ind, out, depth=0, nosplit=False):
    if EMIT and not nosplit and depth > 0 and depth % SPLIT == 0:
        split_here(s, ind, out, depth)
        return
    STATS['nodes'] += 1
    if STATS['nodes'] % 200000 == 0: sys.stderr.write('progress %s\n' % STATS); sys.stderr.flush()
    if not EMIT: out = _Null()
    pad = '  ' * ind
    if depth > 200: raise RuntimeError('too deep')
    c4 = find_c4(s)
    if c4 and c4[0] == 'c4':
        u, t1, v, t2, n1, n2 = c4[1]
        STATS['c4'] += 1
        out.append(pad + 'exact c4_contra hC4 %s %s %s %s %s %s' % (
            adj_term(s, u, t1), adj_term(s, t1, v), adj_term(s, v, t2), adj_term(s, t2, u), n1, n2))
        return
    p = forced_p8(s)
    if p:
        STATS['p8'] += 1
        args = [adj_term(s, p[i], p[i + 1]) for i in range(PL - 1)]
        for i in range(PL):
            for j in range(i + 2, PL):
                args.append(nadj_term(s, p[i], p[j]))
        out.append(pad + 'exact no_%s hP (isInducedPath_%s' % (WORD, WORD))
        for k in range(0, len(args), 4):
            out.append(pad + '  ' + ' '.join(args[k:k + 4]))
        out.append(pad + '  )')
        return
    if PROP:
        if propagate(s, out, pad):
            p = forced_p8(s)
            if p:
                STATS['p8'] += 1
                args = [adj_term(s, p[i], p[i + 1]) for i in range(PL - 1)]
                for i in range(PL):
                    for j in range(i + 2, PL):
                        args.append(nadj_term(s, p[i], p[j]))
                out.append(pad + 'exact no_%s hP (isInducedPath_%s' % (WORD, WORD))
                for k in range(0, len(args), 4):
                    out.append(pad + '  ' + ' '.join(args[k:k + 4]))
                out.append(pad + '  )')
                return
            c4 = find_c4(s)
    br = best_branch(s)
    if br is None and c4 and c4[0] == 'need':
        # equality branch on the pair whose distinctness is missing
        x, y = c4[1]
        CNT[0] += 1; h = 'e%d' % CNT[0]; STATS['eqbr'] += 1
        out.append(pad + 'by_cases %s : %s = %s' % (h, NAMES[x], NAMES[y]))
        # positive: subst eliminates y
        s1 = s.copy()
        blk = ['subst %s' % h]
        r = merge(s1, x, y, blk, '')
        if r != 'closed':
            closed = False
            if KIND[x] == 'L2':
                sub = []
                do_merge_parents(s1, x, sub, ind + 1)
                if sub and sub[-1] == '__closed__':
                    blk.extend(sub[:-1]); closed = True
                else:
                    blk.extend(sub)
            if not closed:
                inner = []
                solve(s1, ind + 1, inner, depth + 1)
                blk.extend(inner)
        emit_bullet(out, pad, blk, ind)
        s2 = s.copy(); s2.ne[frozenset((x, y))] = (h, (x, y))
        inner = []
        solve(s2, ind + 1, inner, depth + 1)
        emit_bullet(out, pad, inner, ind)
        return
    if br is None: br = any_undecided(s)
    if br is None:
        raise RuntimeError('open leaf')
    u, v = br
    CNT[0] += 1; h = 'h%d' % CNT[0]
    out.append(pad + 'by_cases %s : G.Adj %s %s' % (h, NAMES[u], NAMES[v]))
    # positive
    s1 = s.copy(); s1.facts[frozenset((u, v))] = (1, h, (u, v))
    blk = []
    pos_merge = None
    if KIND[u] == 'L1' and KIND[v] == 'L2' and s1.par(v) != u: pos_merge = (u, v)
    elif KIND[v] == 'L1' and KIND[u] == 'L2' and s1.par(u) != v: pos_merge = (v, u)
    if pos_merge:
        y, w = pos_merge; pw = s1.par(w)
        hy = adj_term(s1, y, w)
        net = ne_term(s, y, pw)
        if net:
            # y != par(w): C4  w - y - c - par(w)
            STATS['c4'] += 1
            blk.append('exact c4_contra hC4 %s %s %s %s %s %s' % (
                adj_term(s1, w, y), adj_term(s1, y, IDX['c']), adj_term(s1, IDX['c'], pw), adj_term(s1, pw, w),
                ne_term(s1, w, IDX['c']), net))
        else:
            STATS['merge'] += 1
            blk.append('obtain rfl := same_par hC4 %s %s %s %s %s' % (
                ne_term(s1, w, IDX['c']), adj_term(s1, IDX['c'], y), hy, adj_term(s1, IDX['c'], pw), adj_term(s1, pw, w)))
            r = merge(s1, y, pw, blk, '')
            if r == 'closed':
                STATS['conflict'] += 1
            else:
                inner = []
                solve(s1, ind + 1, inner, depth + 1)
                blk.extend(inner)
    else:
        inner = []
        solve(s1, ind + 1, inner, depth + 1)
        blk.extend(inner)
    emit_bullet(out, pad, blk, ind)
    s2 = s.copy(); s2.facts[frozenset((u, v))] = (0, h, (u, v))
    inner = []
    solve(s2, ind + 1, inner, depth + 1)
    emit_bullet(out, pad, inner, ind)

def do_merge_parents(s, x, sub, ind):
    """after merging two L2 names into x, their parents must merge too (unique parent)."""
    # find two parent classes adjacent to x among L1
    ps = [z for z in s.classes() if KIND[z] == 'L1' and s.get(x, z) == 1]
    if len(ps) >= 2:
        p1, p2 = ps[0], ps[1]
        sub.append('obtain rfl := same_par hC4 %s %s %s %s %s' % (
            ne_term(s, x, IDX['c']), adj_term(s, IDX['c'], p1), adj_term(s, p1, x), adj_term(s, IDX['c'], p2), adj_term(s, p2, x)))
        r = merge(s, p1, p2, sub, '')
        if r == 'closed': sub.append('__closed__')

def emit_bullet(out, pad, blk, ind):
    if not EMIT: return
    blk = [b for b in blk if b != '__closed__']
    if not blk: raise RuntimeError('empty block')
    first = blk[0].lstrip()
    out.append(pad + '· ' + first)
    for b in blk[1:]:
        out.append(b if b.startswith(pad + '  ') else pad + '  ' + b.lstrip())

if __name__ == '__main__':
    s = init_state()
    out = []
    solve(s, 1, out)
    sys.stderr.write('STATS %s\n' % STATS)
    hyps = []
    for (h, k, x, y) in ROOT:
        X, Y = NAMES[x], NAMES[y]
        if k == 'adj': hyps.append('(%s : G.Adj %s %s)' % (h, X, Y))
        elif k == 'nadj': hyps.append('(%s : ¬ G.Adj %s %s)' % (h, X, Y))
        else: hyps.append('(%s : %s ≠ %s)' % (h, X, Y))
    print('\n\n'.join(LEMMAS))
    print()
    print('set_option maxHeartbeats 0 in')
    print('set_option maxRecDepth 100000 in')
    print('/-- **NH(%d), local form.** Generated by work/nh_split.py (lazy DPLL with name merging, split every %d levels). -/' % (K, SPLIT))
    print('lemma nh%d_local (hC4 : ¬ HasC4 G) (hP : path G ≤ %d) {%s : α}' % (K, PL - 1, ' '.join(NAMES)))
    for k in range(0, len(hyps), 4):
        print('    ' + ' '.join(hyps[k:k + 4]))
    print('    : False := by')
    print('\n'.join(out))
