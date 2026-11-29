import FormalConjectures.WrittenOnTheWallII.GraphConjecture133

/-!
Lean week hunt, evening hour (2026-11-21). The core step of Fan Chung's proof of the
Erdős–Saks–Sós induced-path theorem (ESS 1986, proof of Thm 2.2), stated for any connected
graph and against the repo's own isInducedPath.

Core lemma: if p = P_0..P_R is a shortest walk (R ≥ 2), q = Q_0..Q_m a shortest walk from
P_0 to w with m + 1 ≤ R, and dist(P_2, w) ≥ R, then G has an induced path on ≥ 2R − 1 vertices.
-/

open SimpleGraph

namespace LeanHuntESS

variable {V : Type*} {G : SimpleGraph V}

lemma dist_getVert_le {u v : V} (p : G.Walk u v) {i j : ℕ} (hij : i ≤ j) :
    G.dist (p.getVert i) (p.getVert j) ≤ j - i := by
  have h := G.dist_le ((p.drop i).take (j - i))
  have h2 : G.dist (p.getVert i) ((p.drop i).getVert (j - i)) ≤ j - i :=
    le_trans h (by rw [Walk.take_length]; omega)
  rwa [Walk.drop_getVert, Nat.add_sub_cancel' hij] at h2

lemma dist_getVert_eq (hconn : G.Connected) {u v : V} (p : G.Walk u v)
    (hp : p.length = G.dist u v) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    G.dist (p.getVert i) (p.getVert j) = j - i := by
  have hle := dist_getVert_le p hij
  have h1 : G.dist u v ≤ G.dist u (p.getVert i) + G.dist (p.getVert i) v := hconn.dist_triangle
  have h2 : G.dist (p.getVert i) v ≤ G.dist (p.getVert i) (p.getVert j) +
      G.dist (p.getVert j) v := hconn.dist_triangle
  have h3 := dist_getVert_le p (Nat.zero_le i)
  rw [Walk.getVert_zero] at h3
  have h4 := dist_getVert_le p hj
  rw [Walk.getVert_length] at h4
  omega

/-- A function whose values below N are pairwise distinct and adjacent exactly at
consecutive indices gives an induced path (repo definition). -/
lemma isInducedPath_of_fn (f : ℕ → V) (N : ℕ)
    (hinj : ∀ i j, i < j → j < N → f i ≠ f j)
    (hadj : ∀ i j, i < j → j < N → (G.Adj (f i) (f j) ↔ j = i + 1)) :
    G.isInducedPath ((List.range N).map f) := by
  refine ⟨?_, ?_⟩
  · apply List.Nodup.map_on _ List.nodup_range
    intro x hx y hy hxy
    rw [List.mem_range] at hx hy
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact hinj x y h hy hxy
    · exact hinj y x h hx hxy.symm
  · intro i j
    have hi : i.val < N := by have := i.isLt; simpa using this
    have hj : j.val < N := by have := j.isLt; simpa using this
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range]
    rcases lt_trichotomy i.val j.val with h | h | h
    · rw [hadj _ _ h hj]; omega
    · rw [h]; simp
    · rw [G.adj_comm, hadj _ _ h hi]; omega

section core

variable (hconn : G.Connected) {a b w : V} (p : G.Walk a b) (hp : p.length = G.dist a b)
  (q : G.Walk a w) (hq : q.length = G.dist a w)
  (hR : 2 ≤ p.length) (hw0 : q.length + 1 ≤ p.length)
  (hw2 : p.length ≤ G.dist (p.getVert 2) w)
include hconn hp hq hR hw0 hw2

/-- (C1) far part of p is at distance ≥ 2 from q. -/
lemma two_le_dist_far {j k : ℕ} (hj2 : 2 ≤ j) (hj : j ≤ p.length) (hk : k ≤ q.length) :
    2 ≤ G.dist (p.getVert j) (q.getVert k) := by
  by_contra hlt
  have e1 := dist_getVert_eq hconn p hp (Nat.zero_le j) hj
  rw [Walk.getVert_zero] at e1
  have e2 := dist_getVert_eq hconn q hq (Nat.zero_le k) hk
  rw [Walk.getVert_zero] at e2
  have e3 := dist_getVert_eq hconn q hq hk le_rfl
  rw [Walk.getVert_length] at e3
  have e4 := dist_getVert_le p hj2
  have t1 : G.dist a (p.getVert j) ≤ G.dist a (q.getVert k) + G.dist (q.getVert k) (p.getVert j) :=
    hconn.dist_triangle
  have t2 : G.dist (p.getVert 2) w ≤ G.dist (p.getVert 2) (p.getVert j) +
      G.dist (p.getVert j) w := hconn.dist_triangle
  have t3 : G.dist (p.getVert j) w ≤ G.dist (p.getVert j) (q.getVert k) +
      G.dist (q.getVert k) w := hconn.dist_triangle
  rw [G.dist_comm (u := q.getVert k)] at t1
  omega

/-- (C2) the second vertex of p never meets q past its start, and touches it only at Q_1
when q is as long as allowed. -/
lemma dist_near (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ q.length) :
    G.dist (p.getVert 1) (q.getVert k) ≠ 0 ∧
      (G.dist (p.getVert 1) (q.getVert k) = 1 → k = 1 ∧ q.length + 1 = p.length) := by
  have e3 := dist_getVert_eq hconn q hq hk le_rfl
  rw [Walk.getVert_length] at e3
  have e4 := dist_getVert_eq hconn p hp (show 1 ≤ 2 by omega) hR
  have e4' : G.dist (p.getVert 2) (p.getVert 1) = 1 := by
    have h := e4; rw [G.dist_comm] at h; omega
  have t2 : G.dist (p.getVert 2) w ≤ G.dist (p.getVert 2) (p.getVert 1) +
      G.dist (p.getVert 1) w := hconn.dist_triangle
  have t3 : G.dist (p.getVert 1) w ≤ G.dist (p.getVert 1) (q.getVert k) +
      G.dist (q.getVert k) w := hconn.dist_triangle
  constructor <;> omega

/-- (C3) q is not too short. -/
lemma q_long : p.length ≤ q.length + 2 := by
  have e4 := dist_getVert_eq hconn p hp (Nat.zero_le 2) hR
  rw [Walk.getVert_zero] at e4
  have e4' : G.dist (p.getVert 2) a = 2 := by
    have h := e4; rw [G.dist_comm] at h; omega
  have t : G.dist (p.getVert 2) w ≤ G.dist (p.getVert 2) a + G.dist a w := hconn.dist_triangle
  omega

/-- The glued path P_R..P_1 (P_0) Q_s..Q_m is induced (s = 0: no P_1–Q_1 edge; s = 1: there is one). -/
theorem chung_path (s : ℕ) (hs : s ≤ 1)
    (hA : s = 0 → ¬ (1 ≤ q.length ∧ G.Adj (p.getVert 1) (q.getVert 1)))
    (hB : s = 1 → 1 ≤ q.length ∧ G.Adj (p.getVert 1) (q.getVert 1)) :
    G.isInducedPath ((List.range (p.length + q.length + 1 - s)).map
      (fun i => if i < p.length then p.getVert (p.length - i) else q.getVert (i - p.length + s))) := by
  set f : ℕ → V := fun i => if i < p.length then p.getVert (p.length - i)
    else q.getVert (i - p.length + s) with hf
  have key : ∀ i j, i < j → j < p.length + q.length + 1 - s →
      G.dist (f i) (f j) ≠ 0 ∧ (G.dist (f i) (f j) = 1 ↔ j = i + 1) := by
    intro i j hij hjN
    by_cases hjR : j < p.length
    · have hfi : f i = p.getVert (p.length - i) := if_pos (by omega)
      have hfj : f j = p.getVert (p.length - j) := if_pos hjR
      rw [hfi, hfj, G.dist_comm, dist_getVert_eq hconn p hp (by omega) (by omega)]
      omega
    · have hfj : f j = q.getVert (j - p.length + s) := if_neg hjR
      by_cases hiR : i < p.length
      · have hfi : f i = p.getVert (p.length - i) := if_pos hiR
        rw [hfi, hfj]
        by_cases hA2 : 2 ≤ p.length - i
        · have h2 := two_le_dist_far hconn p hp q hq hR hw0 hw2 hA2 (by omega)
            (show j - p.length + s ≤ q.length by omega)
          omega
        · have hi1 : p.length - i = 1 := by omega
          rw [hi1]
          by_cases hB0 : j - p.length + s = 0
          · rw [hB0, Walk.getVert_zero]
            have e := dist_getVert_eq hconn p hp (Nat.zero_le 1) (by omega)
            rw [Walk.getVert_zero, G.dist_comm] at e
            rw [e]; omega
          · have hn := dist_near hconn p hp q hq hR hw0 hw2 (j - p.length + s) (by omega) (by omega)
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with h0 | h1
            · refine ⟨hn.1, ?_⟩
              constructor
              · intro hd
                obtain ⟨hk1, _⟩ := hn.2 hd
                exfalso
                apply hA h0
                refine ⟨by omega, ?_⟩
                rw [hk1] at hd
                rw [← dist_eq_one_iff_adj]
                exact hd
              · intro h; omega
            · refine ⟨hn.1, ?_⟩
              constructor
              · intro hd; have := (hn.2 hd).1; omega
              · intro h
                have hk : j - p.length + s = 1 := by omega
                rw [hk, dist_eq_one_iff_adj]
                exact (hB h1).2
      · have hfi : f i = q.getVert (i - p.length + s) := if_neg hiR
        rw [hfi, hfj, dist_getVert_eq hconn q hq (by omega) (by omega)]
        omega
  apply isInducedPath_of_fn f
  · intro i j hij hjN heq
    have := (key i j hij hjN).1
    rw [heq, SimpleGraph.dist_self] at this
    exact this rfl
  · intro i j hij hjN
    rw [← dist_eq_one_iff_adj]
    exact (key i j hij hjN).2

/-- **Chung core.** Under the section hypotheses, G has an induced path on ≥ 2R − 1 vertices. -/
theorem chung_core : ∃ l : List V, G.isInducedPath l ∧ 2 * p.length - 1 ≤ l.length := by
  have hC3 := q_long hconn p hp q hq hR hw0 hw2
  by_cases hB : 1 ≤ q.length ∧ G.Adj (p.getVert 1) (q.getVert 1)
  · have hlen := ((dist_near hconn p hp q hq hR hw0 hw2 1 le_rfl hB.1).2
      (dist_eq_one_iff_adj.mpr hB.2)).2
    refine ⟨_, chung_path hconn p hp q hq hR hw0 hw2 1 le_rfl (by intro h; omega) (fun _ => hB), ?_⟩
    simp only [List.length_map, List.length_range]
    omega
  · refine ⟨_, chung_path hconn p hp q hq hR hw0 hw2 0 (by omega) (fun _ => hB) (by intro h; omega), ?_⟩
    simp only [List.length_map, List.length_range]
    omega

end core

/-- **ESS, critical step** (Chung's wiring, no subgraphs). If v₀ sees every vertex except v_r within
r − 1, sees v_r at distance r ≥ 2, and every vertex has some vertex at distance ≥ r (i.e. r ≤ rad),
then G has an induced path on ≥ 2r − 1 vertices. -/
theorem ess_critical_step (hconn : G.Connected) (r : ℕ) (hr : 2 ≤ r) (v0 vr : V)
    (hfar : G.dist v0 vr = r) (hclose : ∀ x, x ≠ vr → G.dist v0 x + 1 ≤ r)
    (hecc : ∀ y, ∃ x, r ≤ G.dist y x) :
    ∃ l : List V, G.isInducedPath l ∧ 2 * r - 1 ≤ l.length := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist v0 vr
  obtain ⟨w, hw⟩ := hecc (p.getVert 2)
  have hwr : w ≠ vr := by
    rintro rfl
    have e := dist_getVert_eq hconn p hp (show 2 ≤ p.length by omega) le_rfl
    rw [Walk.getVert_length] at e
    omega
  obtain ⟨q, hq⟩ := hconn.exists_walk_length_eq_dist v0 w
  have hw0 : q.length + 1 ≤ p.length := by rw [hq, hp, hfar]; exact hclose w hwr
  obtain ⟨l, hl, hlen⟩ := chung_core hconn p hp q hq (by omega) hw0 (by omega)
  exact ⟨l, hl, by omega⟩

/-- The critical step with only r ≤ dist v0 vr (the equality is forced). -/
theorem ess_critical_step' (hconn : G.Connected) (r : ℕ) (hr : 2 ≤ r) (v0 vr : V)
    (hfar : r ≤ G.dist v0 vr) (hclose : ∀ x, x ≠ vr → G.dist v0 x + 1 ≤ r)
    (hecc : ∀ y, ∃ x, r ≤ G.dist y x) :
    ∃ l : List V, G.isInducedPath l ∧ 2 * r - 1 ≤ l.length := by
  apply ess_critical_step hconn r hr v0 vr _ hclose hecc
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist v0 vr
  have e := dist_getVert_eq hconn p hp (Nat.zero_le (p.length - 1)) (by omega)
  rw [Walk.getVert_zero] at e
  have e2 := dist_getVert_eq hconn p hp (show p.length - 1 ≤ p.length by omega) le_rfl
  rw [Walk.getVert_length] at e2
  have hne : p.getVert (p.length - 1) ≠ vr := by
    intro h
    rw [h, SimpleGraph.dist_self] at e2
    omega
  have := hclose _ hne
  omega

/-- Induced paths of an induced subgraph are induced paths of the graph. -/
lemma isInducedPath_map_val {s : Set V} (l : List s) (h : (G.induce s).isInducedPath l) :
    G.isInducedPath (l.map Subtype.val) := by
  refine ⟨List.Nodup.map Subtype.val_injective h.1, ?_⟩
  intro i j
  have hi : i.val < l.length := by simpa using i.isLt
  have hj : j.val < l.length := by simpa using j.isLt
  have := h.2 ⟨i.val, hi⟩ ⟨j.val, hj⟩
  simp only [List.get_eq_getElem, List.getElem_map] at this ⊢
  exact this

/-- Distances can only shrink when passing from an induced subgraph to the graph. -/
lemma dist_le_dist_induce {s : Set V} (hc : (G.induce s).Connected) (x y : s) :
    G.dist x y ≤ (G.induce s).dist x y := by
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist x y
  have := G.dist_le (p.map (Embedding.induce s).toHom)
  rw [Walk.length_map] at this
  rw [← hp]
  exact this

universe u

/-- **Erdős–Saks–Sós**, radius-free form: if every vertex of a connected finite graph has some
vertex at distance ≥ r, the graph has an induced path on ≥ 2r − 1 vertices. -/
theorem ess_radGe : ∀ (n : ℕ) {W : Type u} [Fintype W] [DecidableEq W] (H : SimpleGraph W),
    Fintype.card W = n → H.Connected → ∀ r : ℕ, (∀ y, ∃ x, r ≤ H.dist y x) →
    ∃ l : List W, H.isInducedPath l ∧ 2 * r ≤ l.length + 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro W _ _ H hn hconn r hecc
  by_cases hr : r ≤ 1
  · obtain ⟨x⟩ := hconn.nonempty
    refine ⟨[x], ⟨List.nodup_singleton x, ?_⟩, by simp; omega⟩
    intro i j
    have hi1 : i.val < 1 := i.isLt
    have hj1 : j.val < 1 := j.isLt
    have hi : i.val = 0 := by omega
    have hj : j.val = 0 := by omega
    have hij : i = j := Fin.ext (by omega)
    subst hij
    simp
  · have hr2 : 2 ≤ r := by omega
    have hnt : Nontrivial W := by
      obtain ⟨x⟩ := hconn.nonempty
      obtain ⟨y, hy⟩ := hecc x
      refine ⟨⟨x, y, ?_⟩⟩
      rintro rfl
      rw [SimpleGraph.dist_self] at hy
      omega
    obtain ⟨v, hv⟩ := hconn.exists_connected_induce_compl_singleton_of_finite_nontrivial
    by_cases hrad : ∀ y : ({v}ᶜ : Set W), ∃ x, r ≤ (H.induce ({v}ᶜ : Set W)).dist y x
    · have hcard : Fintype.card ({v}ᶜ : Set W) < n := by
        rw [← hn]
        exact Fintype.card_subtype_lt (p := fun a => a ∈ ({v}ᶜ : Set W)) (x := v) (by simp)
      obtain ⟨l, hl, hlen⟩ := ih _ hcard (H.induce ({v}ᶜ : Set W)) rfl hv r hrad
      exact ⟨l.map Subtype.val, isInducedPath_map_val l hl, by simpa using hlen⟩
    · push Not at hrad
      obtain ⟨v0, hv0⟩ := hrad
      have hclose : ∀ x, x ≠ v → H.dist v0.val x + 1 ≤ r := by
        intro x hx
        have h1 := dist_le_dist_induce hv v0 ⟨x, by simpa using hx⟩
        have h2 := hv0 ⟨x, by simpa using hx⟩
        simp only at h1
        omega
      have hfar : r ≤ H.dist v0.val v := by
        obtain ⟨z, hz⟩ := hecc v0.val
        by_cases hzv : z = v
        · subst hzv; exact hz
        · have := hclose z hzv
          omega
      obtain ⟨l, hl, hlen⟩ := ess_critical_step' hconn r hr2 v0.val v hfar hclose hecc
      exact ⟨l, hl, by omega⟩

/-- **Erdős–Saks–Sós (1986), Theorem 2.2**, against the repo's own path and Mathlib's radius:
every connected finite graph of radius r has an induced path on 2r − 1 vertices. -/
theorem erdos_saks_sos {α : Type u} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    (hconn : G.Connected) : 2 * G.radius.toNat ≤ path G + 1 := by
  obtain ⟨l, hl, hlen⟩ := ess_radGe _ G rfl hconn G.radius.toNat (by
    intro y
    obtain ⟨x, hx⟩ := G.exists_edist_eq_eccent_of_finite y
    refine ⟨x, ?_⟩
    have h1 : G.radius ≤ G.eccent y := G.radius_le_eccent
    rw [← hx, ← (hconn.preconnected y x).coe_dist_eq_edist] at h1
    have := ENat.toNat_le_toNat h1 (ENat.natCast_ne_top _)
    simpa using this)
  have := length_le_path_of_isInducedPath G l hl
  omega

end LeanHuntESS

/-! ### Consequence for WOWII 133 (repo statement)
Copies of two session-1 lemmas (C133Partial.lean) so this file stands alone, then the corollary. -/

namespace LeanHuntESS133

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

lemma not_adj_getVert_of_length_eq_dist {β : Type*} {G : SimpleGraph β} {u v : β}
    (p : G.Walk u v) (hp : p.length = G.dist u v) {i j : ℕ} (hij : i + 2 ≤ j)
    (hj : j ≤ p.length) : ¬ G.Adj (p.getVert i) (p.getVert j) := by
  intro h
  let w : G.Walk u v := (p.take i).append (Walk.cons h (p.drop j))
  have hlen : w.length = i + 1 + (p.length - j) := by
    simp only [w, Walk.length_append, Walk.take_length, Walk.length_cons, Walk.drop_length]
    omega
  have := G.dist_le w
  omega

theorem support_isInducedPath_of_length_eq_dist {β : Type*} {G : SimpleGraph β} {u v : β}
    (p : G.Walk u v) (hp : p.length = G.dist u v) : G.isInducedPath p.support := by
  refine ⟨(p.isPath_of_length_eq_dist hp).support_nodup, ?_⟩
  intro i j
  have hi : i.val ≤ p.length := by
    have := i.isLt; have h2 := p.length_support; omega
  have hj : j.val ≤ p.length := by
    have := j.isLt; have h2 := p.length_support; omega
  simp only [List.get_eq_getElem]
  rw [← p.getVert_eq_support_getElem hi, ← p.getVert_eq_support_getElem hj]
  constructor
  · intro h
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · by_contra hne
      exact not_adj_getVert_of_length_eq_dist p hp (by omega) hj h
    · rw [heq] at h
      exact absurd h G.irrefl
    · by_contra hne
      exact not_adj_getVert_of_length_eq_dist p hp (by omega) hi h.symm
  · rintro (h | h)
    · rw [← h]; exact p.adj_getVert_succ (by omega)
    · rw [← h]; exact (p.adj_getVert_succ (by omega)).symm

theorem radius_toNat_add_one_le_path (G : SimpleGraph α) (h : G.Connected) :
    G.radius.toNat + 1 ≤ path G := by
  obtain ⟨u, v, huv⟩ := G.exists_edist_eq_radius_of_finite
  rw [← huv, ← (h.preconnected u v).coe_dist_eq_edist, ENat.toNat_natCast]
  obtain ⟨p, hp⟩ := (h.preconnected u v).exists_walk_length_eq_dist
  have := length_le_path_of_isInducedPath G p.support
    (support_isInducedPath_of_length_eq_dist p hp)
  rwa [Walk.length_support, hp] at this

/-- **WOWII 133 whenever l(G) ≤ rad(G) − 1**, for every connected graph, against the repo's
own statement. C4 case: rad + 1 ≤ path. C4-free case: rad + l ≤ 2 rad − 1 ≤ path by ESS. -/
theorem conjecture133_of_l_le_rad_sub_one (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hl : l G ≤ (G.radius.toNat : ℝ) - 1) :
    let rad := G.radius.toNat
    let hasC4 := ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
    let cC4 : ℕ := if hasC4 then 0 else 1
    (rad : ℝ) + l G ^ cC4 ≤ (path G : ℝ) := by
  intro rad hasC4 cC4
  by_cases hC4 : hasC4
  · have hc : cC4 = 0 := if_pos hC4
    rw [hc, pow_zero]
    exact_mod_cast radius_toNat_add_one_le_path G h
  · have hc : cC4 = 1 := if_neg hC4
    rw [hc, pow_one]
    have hess : (2 * G.radius.toNat : ℝ) ≤ (path G : ℝ) + 1 := by
      exact_mod_cast LeanHuntESS.erdos_saks_sos G h
    have hrad : (rad : ℝ) = (G.radius.toNat : ℝ) := rfl
    linarith

end LeanHuntESS133

/-! ## Session 2 (2026-11-22): small radius and small l -/

open SimpleGraph

namespace LeanHuntSmall

variable {α : Type*} [Fintype α] [DecidableEq α]
set_option linter.unusedSectionVars false

/-- The repo's C4 predicate (not necessarily induced). -/
def HasC4 (G : SimpleGraph α) : Prop :=
  ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a

lemma not_adj_getVert_of_length_eq_dist {β : Type*} {G : SimpleGraph β} {u v : β}
    (p : G.Walk u v) (hp : p.length = G.dist u v) {i j : ℕ} (hij : i + 2 ≤ j)
    (hj : j ≤ p.length) : ¬ G.Adj (p.getVert i) (p.getVert j) := by
  intro h
  let w : G.Walk u v := (p.take i).append (Walk.cons h (p.drop j))
  have hlen : w.length = i + 1 + (p.length - j) := by
    simp only [w, Walk.length_append, Walk.take_length, Walk.length_cons, Walk.drop_length]
    omega
  have := G.dist_le w
  omega

theorem support_isInducedPath_of_length_eq_dist {β : Type*} {G : SimpleGraph β} {u v : β}
    (p : G.Walk u v) (hp : p.length = G.dist u v) : G.isInducedPath p.support := by
  refine ⟨(p.isPath_of_length_eq_dist hp).support_nodup, ?_⟩
  intro i j
  have hi : i.val ≤ p.length := by
    have := i.isLt; have h2 := p.length_support; omega
  have hj : j.val ≤ p.length := by
    have := j.isLt; have h2 := p.length_support; omega
  simp only [List.get_eq_getElem]
  rw [← p.getVert_eq_support_getElem hi, ← p.getVert_eq_support_getElem hj]
  constructor
  · intro h
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · by_contra hne
      exact not_adj_getVert_of_length_eq_dist p hp (by omega) hj h
    · rw [heq] at h
      exact absurd h G.irrefl
    · by_contra hne
      exact not_adj_getVert_of_length_eq_dist p hp (by omega) hi h.symm
  · rintro (h | h)
    · rw [← h]; exact p.adj_getVert_succ (by omega)
    · rw [← h]; exact (p.adj_getVert_succ (by omega)).symm

/-- Any distance gives an induced path one vertex longer. -/
lemma dist_add_one_le_path (G : SimpleGraph α) (hconn : G.Connected) (x y : α) :
    G.dist x y + 1 ≤ path G := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist x y
  have := length_le_path_of_isInducedPath G p.support
    (support_isInducedPath_of_length_eq_dist p hp)
  rwa [Walk.length_support, hp] at this

/-- An explicit induced path on four vertices. -/
lemma isInducedPath_four {G : SimpleGraph α} {a b c d : α} (hab : G.Adj a b) (hbc : G.Adj b c)
    (hcd : G.Adj c d) (nac : ¬ G.Adj a c) (nbd : ¬ G.Adj b d) (nad : ¬ G.Adj a d) :
    G.isInducedPath [a, b, c, d] := by
  have h1 : a ≠ b := G.ne_of_adj hab
  have h2 : b ≠ c := G.ne_of_adj hbc
  have h3 : c ≠ d := G.ne_of_adj hcd
  have h4 : a ≠ c := by intro h; rw [h] at nad; exact nad hcd
  have h5 : b ≠ d := by intro h; rw [h] at hab; exact nad hab
  have h6 : a ≠ d := by intro h; rw [h] at nac; exact nac hcd.symm
  have nca : ¬ G.Adj c a := fun h => nac h.symm
  have ndb : ¬ G.Adj d b := fun h => nbd h.symm
  have nda : ¬ G.Adj d a := fun h => nad h.symm
  refine ⟨?_, ?_⟩
  · simp [h1, h2, h3, h4, h5, h6]
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [hab, hbc, hcd, hab.symm, hbc.symm, hcd.symm, nac, nbd, nad, nca, ndb, nda]

lemma exists_mid_of_dist_eq_two {G : SimpleGraph α} (hconn : G.Connected) {x z : α}
    (h : G.dist x z = 2) : ∃ y, G.Adj x y ∧ G.Adj y z := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist x z
  refine ⟨p.getVert 1, ?_, ?_⟩
  · have := p.adj_getVert_succ (i := 0) (by omega)
    simpa using this
  · have := p.adj_getVert_succ (i := 1) (by omega)
    rwa [show 1 + 1 = p.length by omega, Walk.getVert_length] at this

lemma not_adj_of_two_le_dist {G : SimpleGraph α} {x z : α} (h : 2 ≤ G.dist x z) :
    ¬ G.Adj x z := by
  intro ha
  rw [dist_eq_one_iff_adj.mpr ha] at h
  omega

lemma ne_of_two_le_dist {G : SimpleGraph α} {x z : α} (h : 2 ≤ G.dist x z) : x ≠ z := by
  rintro rfl
  rw [SimpleGraph.dist_self] at h
  omega

/-- **Induced P4 in C4-free graphs of radius ≥ 2.** If G is connected, has no 4-cycle, and
every vertex has some vertex at distance ≥ 2, then G has an induced path on 4 vertices. -/
theorem four_le_path_of_C4free (G : SimpleGraph α) (hconn : G.Connected) (hC4 : ¬ HasC4 G)
    (hecc : ∀ y, ∃ x, 2 ≤ G.dist y x) : 4 ≤ path G := by
  obtain ⟨c⟩ := hconn.nonempty
  obtain ⟨w, hw⟩ := hecc c
  by_cases hw3 : 3 ≤ G.dist c w
  · have := dist_add_one_le_path G hconn c w; omega
  have hw2 : G.dist c w = 2 := by omega
  obtain ⟨y, hcy, hyw⟩ := exists_mid_of_dist_eq_two hconn hw2
  have ncw : ¬ G.Adj c w := not_adj_of_two_le_dist hw
  have ecw : c ≠ w := ne_of_two_le_dist hw
  obtain ⟨z, hz⟩ := hecc y
  by_cases hz3 : 3 ≤ G.dist y z
  · have := dist_add_one_le_path G hconn y z; omega
  have hz2 : G.dist y z = 2 := by omega
  have nyz : ¬ G.Adj y z := not_adj_of_two_le_dist hz
  have eyz : y ≠ z := ne_of_two_le_dist hz
  have ecy : c ≠ y := G.ne_of_adj hcy
  have eyw : y ≠ w := G.ne_of_adj hyw
  by_cases hzc : G.Adj z c
  · by_cases hzw : G.Adj z w
    · exfalso
      exact hC4 ⟨c, y, w, z, ecy, ecw, (G.ne_of_adj hzc).symm, eyw, eyz,
        (G.ne_of_adj hzw).symm, hcy, hyw, hzw.symm, hzc⟩
    · -- w - y - c - z
      have := length_le_path_of_isInducedPath G _
        (isInducedPath_four hyw.symm hcy.symm hzc.symm (fun h => ncw h.symm) nyz
          (fun h => hzw h.symm))
      simpa using this
  · by_cases hzw : G.Adj z w
    · -- c - y - w - z
      have := length_le_path_of_isInducedPath G _
        (isInducedPath_four hcy hyw hzw.symm ncw nyz (fun h => hzc h.symm))
      simpa using this
    · obtain ⟨t, hyt, htz⟩ := exists_mid_of_dist_eq_two hconn hz2
      by_cases hct : G.Adj c t
      · by_cases hwt : G.Adj w t
        · exfalso
          exact hC4 ⟨c, y, w, t, ecy, ecw, G.ne_of_adj hct, eyw, G.ne_of_adj hyt,
            G.ne_of_adj hwt, hcy, hyw, hwt, hct.symm⟩
        · -- w - y - t - z
          have := length_le_path_of_isInducedPath G _
            (isInducedPath_four hyw.symm hyt htz hwt nyz (fun h => hzw h.symm))
          simpa using this
      · -- c - y - t - z
        have := length_le_path_of_isInducedPath G _
          (isInducedPath_four hcy hyt htz hct nyz (fun h => hzc h.symm))
        simpa using this

/-- A vertex whose neighbourhood is a clique has indepNeighborsCard ≤ 1. -/
lemma indepNeighborsCard_le_one {G : SimpleGraph α} (x : α)
    (h : ∀ u v, G.Adj x u → G.Adj x v → u ≠ v → G.Adj u v) : indepNeighborsCard G x ≤ 1 := by
  unfold indepNeighborsCard
  obtain ⟨s, hs⟩ := (G.induce (G.neighborSet x)).exists_isNIndepSet_indepNum
  rw [← hs.card_eq]
  by_contra hlt
  push Not at hlt
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hlt
  have hind := hs.isIndepSet (Finset.mem_coe.mpr hu) (Finset.mem_coe.mpr hv) huv
  apply hind
  simp only [comap_adj, Function.Embedding.coe_subtype]
  exact h u.val v.val u.2 v.2 (fun e => huv (Subtype.ext e))

/-- Turning a bound on the total into a bound on l. -/
lemma l_le_of_sum_le [Nonempty α] (G : SimpleGraph α) (k : ℕ)
    (h : ∑ v, indepNeighborsCard G v ≤ k * Fintype.card α) : l G ≤ k := by
  unfold l averageIndepNeighbors indepNeighbors
  have hn : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hn, ← Nat.cast_sum]
  exact_mod_cast h

/-- Repo statement, written out once. -/
def Stmt (G : SimpleGraph α) [DecidableRel G.Adj] : Prop :=
  let rad := G.radius.toNat
  let hasC4 := ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
  let cC4 : ℕ := if hasC4 then 0 else 1
  (rad : ℝ) + l G ^ cC4 ≤ (path G : ℝ)

theorem radius_toNat_add_one_le_path [Nontrivial α] (G : SimpleGraph α) (h : G.Connected) :
    G.radius.toNat + 1 ≤ path G := by
  obtain ⟨u, v, huv⟩ := G.exists_edist_eq_radius_of_finite
  rw [← huv, ← (h.preconnected u v).coe_dist_eq_edist, ENat.toNat_natCast]
  exact dist_add_one_le_path G h u v

/-- Reduce the repo statement to the C4-free inequality. -/
lemma stmt_of_C4free [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hfree : ¬ HasC4 G → (G.radius.toNat : ℝ) + l G ≤ path G) : Stmt G := by
  unfold Stmt
  intro rad hasC4 cC4
  by_cases hC4 : hasC4
  · have hc : cC4 = 0 := if_pos hC4
    rw [hc, pow_zero]
    exact_mod_cast radius_toNat_add_one_le_path G h
  · have hc : cC4 = 1 := if_neg hC4
    rw [hc, pow_one]
    exact hfree hC4

/-- **WOWII 133 for every connected graph of radius 1** (any value of l). -/
theorem conjecture133_of_radius_one [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hr : G.radius.toNat = 1) : Stmt G := by
  apply stmt_of_C4free G h
  intro hC4
  rw [hr]
  push_cast
  obtain ⟨c, hc⟩ := G.exists_eccent_eq_radius
  have hrad1 : G.radius = 1 := by
    have hne : G.radius ≠ ⊤ := G.radius_ne_top_iff.mpr h
    rw [← ENat.natCast_toNat hne, hr]; rfl
  have hdom : ∀ v, c ≠ v → G.Adj c v := (G.eccent_le_one_iff c).mp (by rw [hc, hrad1])
  have hpath2 := radius_toNat_add_one_le_path G h
  rw [hr] at hpath2
  by_cases hcomp : ∀ u v, u ≠ v → G.Adj u v
  · have hl : l G ≤ (1 : ℕ) := by
      apply l_le_of_sum_le G 1
      calc ∑ v, indepNeighborsCard G v ≤ ∑ _v : α, 1 :=
            Finset.sum_le_sum (fun v _ => indepNeighborsCard_le_one v
              (fun a b _ _ hab => hcomp a b hab))
        _ = 1 * Fintype.card α := by simp
    have : (2 : ℝ) ≤ path G := by exact_mod_cast hpath2
    push_cast at hl
    linarith
  · push Not at hcomp
    obtain ⟨u, v, huv, nuv⟩ := hcomp
    have hd : 2 ≤ G.dist u v := by
      have h0 : G.dist u v ≠ 0 := by
        intro e; exact huv ((h.preconnected u v).dist_eq_zero_iff.mp e)
      have h1 : G.dist u v ≠ 1 := by
        intro e; exact nuv (dist_eq_one_iff_adj.mp e)
      omega
    have hp3 : 3 ≤ path G := by have := dist_add_one_le_path G h u v; omega
    have hx : ∀ x, x ≠ c → indepNeighborsCard G x ≤ 1 := by
      intro x hxc
      apply indepNeighborsCard_le_one x
      intro a b hxa hxb hab
      by_cases hac : a = c
      · subst hac; exact hdom b (fun e => hab e)
      by_cases hbc : b = c
      · subst hbc; exact (hdom a (fun e => hab e.symm)).symm
      by_contra nab
      exact hC4 ⟨x, a, c, b, G.ne_of_adj hxa, hxc, G.ne_of_adj hxb, hac, hab, fun e => hbc e.symm,
        hxa, (hdom a (fun e => hac e.symm)).symm, hdom b (fun e => hbc e.symm), hxb.symm⟩
    have hcbound : indepNeighborsCard G c ≤ Fintype.card α :=
      le_trans (indepNeighborsCard_le_degree G c) (G.degree_lt_card_verts c).le
    have hl : l G ≤ (2 : ℕ) := by
      apply l_le_of_sum_le G 2
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
      have hrest : ∑ x ∈ Finset.univ.erase c, indepNeighborsCard G x ≤
          ∑ _x ∈ Finset.univ.erase c, 1 :=
        Finset.sum_le_sum (fun x hx' => hx _ (Finset.ne_of_mem_erase hx'))
      have hcard : ∑ _x ∈ Finset.univ.erase c, (1 : ℕ) ≤ Fintype.card α := by
        simp [Finset.card_erase_of_mem]
      omega
    have : (3 : ℝ) ≤ path G := by exact_mod_cast hp3
    push_cast at hl
    linarith

/-- C4-free graphs of radius ≥ 2 have an induced path on 4 vertices (radius form). -/
theorem four_le_path_of_C4free_radius [Nontrivial α] (G : SimpleGraph α) (h : G.Connected)
    (hC4 : ¬ HasC4 G) (hr : 2 ≤ G.radius.toNat) : 4 ≤ path G := by
  apply four_le_path_of_C4free G h hC4
  intro y
  obtain ⟨x, hx⟩ := G.exists_edist_eq_eccent_of_finite y
  refine ⟨x, ?_⟩
  have h1 : G.radius ≤ G.eccent y := G.radius_le_eccent
  rw [← hx, ← (h.preconnected y x).coe_dist_eq_edist] at h1
  have := ENat.toNat_le_toNat h1 (ENat.natCast_ne_top _)
  simp at this
  omega

/-- **WOWII 133 whenever l(G) ≤ 2**, for every connected graph, against the repo's own statement.
rad = 1: conjecture133_of_radius_one. rad = 2, C4-free: induced P4, so 2 + l ≤ 4 ≤ path.
rad ≥ 3: l ≤ 2 ≤ rad − 1, Erdős–Saks–Sós. -/
theorem conjecture133_of_l_le_two [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hl : l G ≤ 2) :
    let rad := G.radius.toNat
    let hasC4 := ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
    let cC4 : ℕ := if hasC4 then 0 else 1
    (rad : ℝ) + l G ^ cC4 ≤ (path G : ℝ) := by
  have hpos : 1 ≤ G.radius.toNat := by
    have hne : G.radius ≠ ⊤ := G.radius_ne_top_iff.mpr h
    have h0 : G.radius ≠ 0 := G.radius_ne_zero_of_nontrivial
    by_contra hlt
    have : G.radius.toNat = 0 := by omega
    rcases ENat.toNat_eq_zero.mp this with e | e
    · exact h0 e
    · exact hne e
  by_cases hr1 : G.radius.toNat = 1
  · exact conjecture133_of_radius_one G h hr1
  by_cases hr2 : G.radius.toNat = 2
  · show Stmt G
    apply stmt_of_C4free G h
    intro hC4
    have h4 := four_le_path_of_C4free_radius G h hC4 (by omega)
    rw [hr2]
    have : (4 : ℝ) ≤ path G := by exact_mod_cast h4
    push_cast
    linarith
  · apply LeanHuntESS133.conjecture133_of_l_le_rad_sub_one G h
    have h3 : (3 : ℝ) ≤ G.radius.toNat := by exact_mod_cast (show 3 ≤ G.radius.toNat by omega)
    linarith

/-- **Combined small cases.** WOWII 133 holds for a connected graph G whenever
rad(G) = 1, or l(G) ≤ 2, or l(G) ≤ rad(G) − 1. -/
theorem conjecture133_of_small [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected)
    (hs : G.radius.toNat = 1 ∨ l G ≤ 2 ∨ l G ≤ (G.radius.toNat : ℝ) - 1) :
    let rad := G.radius.toNat
    let hasC4 := ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
    let cC4 : ℕ := if hasC4 then 0 else 1
    (rad : ℝ) + l G ^ cC4 ≤ (path G : ℝ) := by
  rcases hs with h1 | h2 | h3
  · exact conjecture133_of_radius_one G h h1
  · exact conjecture133_of_l_le_two G h h2
  · exact LeanHuntESS133.conjecture133_of_l_le_rad_sub_one G h h3

/-! ## Claim A: C4-free, a vertex of eccentricity ≤ 2, no induced P5 ⇒ Σ α(N(v)) ≤ 2n -/

/-- An explicit induced path on five vertices. -/
lemma isInducedPath_five {G : SimpleGraph α} {a b c d e : α}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hde : G.Adj d e)
    (nac : ¬ G.Adj a c) (nad : ¬ G.Adj a d) (nae : ¬ G.Adj a e)
    (nbd : ¬ G.Adj b d) (nbe : ¬ G.Adj b e) (nce : ¬ G.Adj c e) :
    G.isInducedPath [a, b, c, d, e] := by
  have h1 : a ≠ b := G.ne_of_adj hab
  have h2 : b ≠ c := G.ne_of_adj hbc
  have h3 : c ≠ d := G.ne_of_adj hcd
  have h4 : d ≠ e := G.ne_of_adj hde
  have h5 : a ≠ c := by intro h; rw [h] at nad; exact nad hcd
  have h6 : a ≠ d := by intro h; rw [h] at nac; exact nac hcd.symm
  have h7 : a ≠ e := by intro h; rw [h] at nad; exact nad hde.symm
  have h8 : b ≠ d := by intro h; rw [h] at hab; exact nad hab
  have h9 : b ≠ e := by intro h; rw [h] at hab; exact nae hab
  have h10 : c ≠ e := by intro h; rw [h] at hbc; exact nbe hbc
  have nca : ¬ G.Adj c a := fun h => nac h.symm
  have nda : ¬ G.Adj d a := fun h => nad h.symm
  have nea : ¬ G.Adj e a := fun h => nae h.symm
  have ndb : ¬ G.Adj d b := fun h => nbd h.symm
  have neb : ¬ G.Adj e b := fun h => nbe h.symm
  have nec : ¬ G.Adj e c := fun h => nce h.symm
  refine ⟨?_, ?_⟩
  · simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [hab, hbc, hcd, hde, hab.symm, hbc.symm, hcd.symm, hde.symm,
        nac, nad, nae, nbd, nbe, nce, nca, nda, nea, ndb, neb, nec]

lemma five_le_path_of {G : SimpleGraph α} {a b c d e : α} (hp : G.isInducedPath [a, b, c, d, e]) :
    5 ≤ path G := by
  have := length_le_path_of_isInducedPath G _ hp
  simpa using this

/-- C4-free: a vertex at distance 2 from c has a unique neighbour adjacent to c. -/
lemma par_unique {G : SimpleGraph α} (hC4 : ¬ HasC4 G) {c v x y : α} (hv : v ≠ c)
    (hcx : G.Adj c x) (hxv : G.Adj x v) (hcy : G.Adj c y) (hyv : G.Adj y v) : x = y := by
  by_contra hxy
  exact hC4 ⟨c, x, v, y, G.ne_of_adj hcx, hv.symm, G.ne_of_adj hcy, G.ne_of_adj hxv, hxy,
    (G.ne_of_adj hyv).symm, hcx, hxv, hyv.symm, hcy.symm⟩

/-- C4-free: inside N(x), every vertex has at most one neighbour (N(x) induces a matching). -/
lemma nbhd_matching {G : SimpleGraph α} (hC4 : ¬ HasC4 G) {x u v w : α} (hxu : G.Adj x u)
    (hxv : G.Adj x v) (hxw : G.Adj x w) (hwu : G.Adj w u) (hwv : G.Adj w v) : u = v := by
  by_contra huv
  exact hC4 ⟨x, u, w, v, G.ne_of_adj hxu, G.ne_of_adj hxw, G.ne_of_adj hxv,
    (G.ne_of_adj hwu).symm, huv, G.ne_of_adj hwv, hxu, hwu.symm, hwv, hxv.symm⟩

lemma par_exists {G : SimpleGraph α} (hconn : G.Connected) {c : α} (hc : ∀ v, G.dist c v ≤ 2)
    {v : α} (hv : v ≠ c) (hcv : ¬ G.Adj c v) : ∃ x, G.Adj c x ∧ G.Adj x v := by
  have h0 : G.dist c v ≠ 0 := fun e =>
    hv ((hconn.preconnected c v).dist_eq_zero_iff.mp e).symm
  have h1 : G.dist c v ≠ 1 := fun e => hcv (dist_eq_one_iff_adj.mp e)
  have h2 := hc v
  exact exists_mid_of_dist_eq_two hconn (by omega)

/-- A cross edge: both ends at distance 2 from c, adjacent, with no common neighbour adjacent to c. -/
def Cross (G : SimpleGraph α) (c u v : α) : Prop :=
  (u ≠ c ∧ ¬ G.Adj c u) ∧ (v ≠ c ∧ ¬ G.Adj c v) ∧ G.Adj u v ∧
    ∀ x, G.Adj c x → G.Adj x u → ¬ G.Adj x v

lemma cross_symm {G : SimpleGraph α} {c u v : α} (h : Cross G c u v) : Cross G c v u :=
  ⟨h.2.1, h.1, h.2.2.1.symm, fun x hcx hxv hxu => h.2.2.2 x hcx hxu hxv⟩

/-- A cross edge forces every neighbour of c to be one of the two parents (else an induced P5). -/
lemma cross_forcing {G : SimpleGraph α} (hC4 : ¬ HasC4 G) (hP : path G ≤ 4) {c u v x y z : α}
    (hx : Cross G c u v) (hcx : G.Adj c x) (hxu : G.Adj x u) (hcy : G.Adj c y) (hyv : G.Adj y v)
    (hcz : G.Adj c z) : z = x ∨ z = y := by
  obtain ⟨⟨hu, hcu⟩, ⟨hv, hcv⟩, huv, hno⟩ := hx
  have hxy : x ≠ y := fun e => hno x hcx hxu (by rw [e]; exact hyv)
  by_contra hz
  push Not at hz
  obtain ⟨hzx, hzy⟩ := hz
  have pu : ∀ t, G.Adj c t → G.Adj t u → t = x := fun t hct htu =>
    (par_unique hC4 hu hcx hxu hct htu).symm
  have pv : ∀ t, G.Adj c t → G.Adj t v → t = y := fun t hct htv =>
    (par_unique hC4 hv hcy hyv hct htv).symm
  by_cases hzx' : G.Adj z x
  · have hzy' : ¬ G.Adj z y := fun h => hxy (nbhd_matching hC4 hcx hcy hcz hzx' h)
    have := five_le_path_of (isInducedPath_five huv hyv.symm hcy.symm hcz
      (fun h => hxy (pu y hcy h.symm).symm) (fun h => hcu h.symm)
      (fun h => hzx (pu z hcz h.symm)) (fun h => hcv h.symm)
      (fun h => hzy (pv z hcz h.symm)) (fun h => hzy' h.symm))
    omega
  · have := five_le_path_of (isInducedPath_five huv.symm hxu.symm hcx.symm hcz
      (fun h => hxy (pv x hcx h.symm)) (fun h => hcv h.symm)
      (fun h => hzy (pv z hcz h.symm)) (fun h => hcu h.symm)
      (fun h => hzx (pu z hcz h.symm)) (fun h => hzx' h.symm))
    omega

/-- Two cross edges with aligned parents are the same edge. -/
lemma cross_same_aux {G : SimpleGraph α} (hC4 : ¬ HasC4 G) (hP : path G ≤ 4)
    {c u v u' v' x y : α} (h1 : Cross G c u v) (h2 : Cross G c u' v')
    (hcx : G.Adj c x) (hxu : G.Adj x u) (hcy : G.Adj c y) (hyv : G.Adj y v)
    (hxu' : G.Adj x u') (hyv' : G.Adj y v') : u = u' ∧ v = v' := by
  obtain ⟨⟨hu, hcu⟩, ⟨hv, hcv⟩, huv, hno⟩ := h1
  obtain ⟨⟨hu', hcu'⟩, ⟨hv', hcv'⟩, huv', hno'⟩ := h2
  have hxy : x ≠ y := fun e => hno x hcx hxu (by rw [e]; exact hyv)
  have pu : ∀ t, G.Adj c t → G.Adj t u → t = x := fun t hct htu =>
    (par_unique hC4 hu hcx hxu hct htu).symm
  have pv : ∀ t, G.Adj c t → G.Adj t v → t = y := fun t hct htv =>
    (par_unique hC4 hv hcy hyv hct htv).symm
  have pu' : ∀ t, G.Adj c t → G.Adj t u' → t = x := fun t hct htu =>
    (par_unique hC4 hu' hcx hxu' hct htu).symm
  have pv' : ∀ t, G.Adj c t → G.Adj t v' → t = y := fun t hct htv =>
    (par_unique hC4 hv' hcy hyv' hct htv).symm
  have key1 : ∀ s, G.Adj s v → G.Adj s v' → s ≠ y → v = v' := by
    intro s hsv hsv' hsy
    by_contra hvv
    exact hC4 ⟨s, v, y, v', G.ne_of_adj hsv, hsy, G.ne_of_adj hsv', (G.ne_of_adj hyv).symm, hvv,
      G.ne_of_adj hyv', hsv, hyv.symm, hyv', hsv'.symm⟩
  have key2 : ∀ s, G.Adj s u → G.Adj s u' → s ≠ x → u = u' := by
    intro s hsu hsu' hsx
    by_contra huu
    exact hC4 ⟨s, u, x, u', G.ne_of_adj hsu, hsx, G.ne_of_adj hsu', (G.ne_of_adj hxu).symm, huu,
      G.ne_of_adj hxu', hsu, hxu.symm, hxu', hsu'.symm⟩
  have huy : u ≠ y := fun e => hcu (by rw [e]; exact hcy)
  have hu'y : u' ≠ y := fun e => hcu' (by rw [e]; exact hcy)
  have hvx : v ≠ x := fun e => hcv (by rw [e]; exact hcx)
  by_cases e1 : u = u'
  · exact ⟨e1, key1 u huv (by rw [e1]; exact huv') huy⟩
  by_cases e2 : v = v'
  · exact ⟨key2 v huv.symm (by rw [e2]; exact huv'.symm) hvx, e2⟩
  exfalso
  have n1 : ¬ G.Adj u v' := fun h => e2 (key1 u huv h huy)
  have n2 : ¬ G.Adj u' v := fun h => e2 (key1 u' h huv' hu'y)
  by_cases a1 : G.Adj u u'
  · by_cases a2 : G.Adj v v'
    · have huv'' : u ≠ v' := fun e => hxy (pv' x hcx (by rw [← e]; exact hxu))
      have hvu' : v ≠ u' := fun e => hxy (pu' y hcy (by rw [← e]; exact hyv)).symm
      exact hC4 ⟨u, v, v', u', G.ne_of_adj huv, huv'', e1, e2, hvu', (G.ne_of_adj huv').symm,
        huv, a2, huv'.symm, a1.symm⟩
    · have := five_le_path_of (isInducedPath_five hcy hyv huv.symm a1 hcv hcu hcu'
        (fun h => hxy (pu y hcy h).symm) (fun h => hxy (pu' y hcy h).symm) (fun h => n2 h.symm))
      omega
  · by_cases a2 : G.Adj v v'
    · have := five_le_path_of (isInducedPath_five hcx hxu huv a2 hcu hcv hcv'
        (fun h => hxy (pv x hcx h)) (fun h => hxy (pv' x hcx h)) n1)
      omega
    · have := five_le_path_of (isInducedPath_five huv'.symm hxu'.symm hxu huv
        (fun h => hxy (pv' x hcx h.symm)) (fun h => n1 h.symm) (fun h => a2 h.symm)
        (fun h => a1 h.symm) n2 (fun h => hxy (pv x hcx h)))
      omega

/-- At most one cross edge. -/
lemma cross_same {G : SimpleGraph α} (hconn : G.Connected) (hC4 : ¬ HasC4 G) (hP : path G ≤ 4)
    {c : α} (hc : ∀ v, G.dist c v ≤ 2) {u v u' v' : α} (h1 : Cross G c u v)
    (h2 : Cross G c u' v') : (u = u' ∧ v = v') ∨ (u = v' ∧ v = u') := by
  obtain ⟨x, hcx, hxu⟩ := par_exists hconn hc h1.1.1 h1.1.2
  obtain ⟨y, hcy, hyv⟩ := par_exists hconn hc h1.2.1.1 h1.2.1.2
  obtain ⟨x', hcx', hxu'⟩ := par_exists hconn hc h2.1.1 h2.1.2
  obtain ⟨y', hcy', hyv'⟩ := par_exists hconn hc h2.2.1.1 h2.2.1.2
  have hx'y' : x' ≠ y' := fun e => h2.2.2.2 x' hcx' hxu' (by rw [e]; exact hyv')
  rcases cross_forcing hC4 hP h1 hcx hxu hcy hyv hcx' with ex | ey <;>
    rcases cross_forcing hC4 hP h1 hcx hxu hcy hyv hcy' with fx | fy
  · exact absurd (ex.trans fx.symm) hx'y'
  · left
    rw [ex] at hxu'
    rw [fy] at hyv'
    exact cross_same_aux hC4 hP h1 h2 hcx hxu hcy hyv hxu' hyv'
  · right
    rw [ey] at hxu'
    rw [fx] at hyv'
    exact cross_same_aux hC4 hP h1 (cross_symm h2) hcx hxu hcy hyv hyv' hxu'
  · exact absurd (ey.trans fy.symm) hx'y'

/-- The clique-cover bound: if the neighbours of x outside R are pairwise adjacent, then
indepNeighborsCard G x ≤ 1 + |R|. -/
lemma indepNeighborsCard_le_one_add {G : SimpleGraph α} (x : α) (R : Finset α)
    (h : ∀ u v, G.Adj x u → G.Adj x v → u ∉ R → v ∉ R → u ≠ v → G.Adj u v) :
    indepNeighborsCard G x ≤ 1 + R.card := by
  unfold indepNeighborsCard
  obtain ⟨s, hs⟩ := (G.induce (G.neighborSet x)).exists_isNIndepSet_indepNum
  rw [← hs.card_eq]
  rw [← Finset.card_filter_add_card_filter_not (s := s) (p := fun u : G.neighborSet x => (u : α) ∈ R)]
  have h1 : (s.filter (fun u : G.neighborSet x => (u : α) ∈ R)).card ≤ R.card := by
    refine Finset.card_le_card_of_injOn (fun u : G.neighborSet x => (u : α)) ?_ ?_
    · intro u hu
      exact (Finset.mem_filter.mp hu).2
    · intro u _ v _ e
      exact Subtype.ext e
  have h2 : (s.filter (fun u : G.neighborSet x => ¬ (u : α) ∈ R)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro u hu v hv
    rw [Finset.mem_filter] at hu hv
    by_contra huv
    have hind := hs.isIndepSet (Finset.mem_coe.mpr hu.1) (Finset.mem_coe.mpr hv.1) huv
    apply hind
    simp only [comap_adj, Function.Embedding.coe_subtype]
    exact h u.val v.val u.2 v.2 hu.2 hv.2 (fun e => huv (Subtype.ext e))
  omega

section ClaimA

variable {G : SimpleGraph α} [DecidableRel G.Adj]

def L1f (G : SimpleGraph α) [DecidableRel G.Adj] (c : α) : Finset α :=
  Finset.univ.filter (fun v => G.Adj c v)

def L2f (G : SimpleGraph α) [DecidableRel G.Adj] (c : α) : Finset α :=
  Finset.univ.filter (fun v => v ≠ c ∧ ¬ G.Adj c v)

def R1f (G : SimpleGraph α) [DecidableRel G.Adj] (c x : α) : Finset α :=
  (L2f G c).filter (fun w => G.Adj x w)

def R2f (G : SimpleGraph α) [DecidableRel G.Adj] (c w : α) : Finset α :=
  (L2f G c).filter (fun v => G.Adj w v ∧ ∀ x, G.Adj c x → G.Adj x w → ¬ G.Adj x v)

lemma bound_c (c : α) : indepNeighborsCard G c ≤ (L1f G c).card := by
  have := indepNeighborsCard_le_degree G c
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter] at this
  exact this

lemma bound_L1 (hC4 : ¬ HasC4 G) {c x : α} (hcx : G.Adj c x) :
    indepNeighborsCard G x ≤ 1 + (R1f G c x).card := by
  apply indepNeighborsCard_le_one_add x
  intro u v hxu hxv hu hv huv
  have hu' : u = c ∨ G.Adj c u := by
    by_contra hh
    push Not at hh
    exact hu (by simp [R1f, L2f, hh.1, hh.2, hxu])
  have hv' : v = c ∨ G.Adj c v := by
    by_contra hh
    push Not at hh
    exact hv (by simp [R1f, L2f, hh.1, hh.2, hxv])
  rcases hu' with hu' | hcu <;> rcases hv' with hv' | hcv
  · exact absurd (hu'.trans hv'.symm) huv
  · rw [hu']; exact hcv
  · rw [hv']; exact hcu.symm
  · exact absurd (nbhd_matching hC4 hcu hcv hcx hxu hxv) huv

lemma bound_L2 (hconn : G.Connected) (hC4 : ¬ HasC4 G) {c w : α} (hc : ∀ v, G.dist c v ≤ 2)
    (hw : w ≠ c) (hcw : ¬ G.Adj c w) : indepNeighborsCard G w ≤ 1 + (R2f G c w).card := by
  obtain ⟨x0, hcx0, hx0w⟩ := par_exists hconn hc hw hcw
  have pw : ∀ t, G.Adj c t → G.Adj t w → t = x0 := fun t hct htw =>
    (par_unique hC4 hw hcx0 hx0w hct htw).symm
  have key : ∀ u, G.Adj w u → u ∉ R2f G c w → u = x0 ∨ G.Adj x0 u := by
    intro u hwu hu
    by_cases hcu : G.Adj c u
    · left; exact pw u hcu hwu.symm
    · have huc : u ≠ c := fun e => hcw (by rw [e] at hwu; exact hwu.symm)
      by_contra hh
      push Not at hh
      apply hu
      simp only [R2f, L2f, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨huc, hcu⟩, hwu, ?_⟩
      intro x hcx hxw hxu
      exact hh.2 (by rw [← pw x hcx hxw]; exact hxu)
  apply indepNeighborsCard_le_one_add w
  intro u v hwu hwv hu hv huv
  rcases key u hwu hu with hu' | hxu <;> rcases key v hwv hv with hv' | hxv
  · exact absurd (hu'.trans hv'.symm) huv
  · rw [hu']; exact hxv
  · rw [hv']; exact hxu.symm
  · exact absurd (nbhd_matching hC4 hxu hxv hx0w hwu hwv) huv

lemma sum_R1 (hconn : G.Connected) (hC4 : ¬ HasC4 G) {c : α} (hc : ∀ v, G.dist c v ≤ 2) :
    ∑ x ∈ L1f G c, (R1f G c x).card = (L2f G c).card := by
  have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := L1f G c)
    (t := L2f G c) (r := fun x w => G.Adj x w)
  simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at h
  refine h.trans ?_
  rw [Finset.card_eq_sum_ones (L2f G c)]
  apply Finset.sum_congr rfl
  intro w hw
  simp only [L2f, Finset.mem_filter, Finset.mem_univ, true_and] at hw
  obtain ⟨x0, hcx0, hx0w⟩ := par_exists hconn hc hw.1 hw.2
  rw [Finset.card_eq_one]
  refine ⟨x0, ?_⟩
  ext y
  simp only [L1f, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨hcy, hyw⟩
    exact par_unique hC4 hw.1 hcy hyw hcx0 hx0w
  · rintro rfl
    exact ⟨hcx0, hx0w⟩

lemma sum_R2 (hconn : G.Connected) (hC4 : ¬ HasC4 G) (hP : path G ≤ 4) {c : α}
    (hc : ∀ v, G.dist c v ≤ 2) : ∑ w ∈ L2f G c, (R2f G c w).card ≤ 2 := by
  have memR2 : ∀ w v, w ∈ L2f G c → v ∈ R2f G c w → Cross G c w v := by
    intro w v hw hv
    simp only [L2f, R2f, Finset.mem_filter, Finset.mem_univ, true_and] at hw hv
    exact ⟨hw, hv.1, hv.2.1, hv.2.2⟩
  by_cases hex : ∃ a b, Cross G c a b
  · obtain ⟨a, b, hab⟩ := hex
    have hab_ne : a ≠ b := G.ne_of_adj hab.2.2.1
    have hb : ∀ w ∈ L2f G c, (R2f G c w).card ≤
        (if w = a then 1 else 0) + (if w = b then 1 else 0) := by
      intro w hw
      have hsub : ∀ v ∈ R2f G c w, (w = a ∧ v = b) ∨ (w = b ∧ v = a) := fun v hv =>
        cross_same hconn hC4 hP hc (memR2 w v hw hv) hab
      by_cases hwa : w = a
      · have hs : R2f G c w ⊆ {b} := by
          intro v hv
          rcases hsub v hv with h | h
          · rw [Finset.mem_singleton]; exact h.2
          · exact absurd (hwa.symm.trans h.1) hab_ne
        have h1 := Finset.card_le_card hs
        rw [Finset.card_singleton] at h1
        rw [if_pos hwa, if_neg (fun e => hab_ne (hwa.symm.trans e))]
        omega
      · by_cases hwb : w = b
        · have hs : R2f G c w ⊆ {a} := by
            intro v hv
            rcases hsub v hv with h | h
            · exact absurd h.1 hwa
            · rw [Finset.mem_singleton]; exact h.2
          have h1 := Finset.card_le_card hs
          rw [Finset.card_singleton] at h1
          rw [if_neg hwa, if_pos hwb]
          omega
        · have hs : R2f G c w ⊆ ∅ := by
            intro v hv
            rcases hsub v hv with h | h
            · exact absurd h.1 hwa
            · exact absurd h.1 hwb
          have h1 := Finset.card_le_card hs
          rw [Finset.card_empty] at h1
          rw [if_neg hwa, if_neg hwb]
          omega
    calc ∑ w ∈ L2f G c, (R2f G c w).card
        ≤ ∑ w ∈ L2f G c, ((if w = a then 1 else 0) + (if w = b then 1 else 0)) :=
          Finset.sum_le_sum hb
      _ = (∑ w ∈ L2f G c, if w = a then 1 else 0) + ∑ w ∈ L2f G c, if w = b then 1 else 0 :=
          Finset.sum_add_distrib
      _ ≤ 1 + 1 := by
          apply Nat.add_le_add
          · rw [Finset.sum_ite_eq']; split_ifs <;> omega
          · rw [Finset.sum_ite_eq']; split_ifs <;> omega
  · push Not at hex
    have hz : ∀ w ∈ L2f G c, (R2f G c w).card ≤ 0 := by
      intro w hw
      have hs : R2f G c w ⊆ ∅ := by
        intro v hv
        exact absurd (memR2 w v hw hv) (hex w v)
      have := Finset.card_le_card hs
      rwa [Finset.card_empty] at this
    have := Finset.sum_le_sum hz
    rw [Finset.sum_const_zero] at this
    omega

lemma card_split (c : α) : Fintype.card α = 1 + (L1f G c).card + (L2f G c).card := by
  have hpt : ∀ v : α, (1 : ℕ) = (if v = c then 1 else 0) + (if G.Adj c v then 1 else 0) +
      (if v ≠ c ∧ ¬ G.Adj c v then 1 else 0) := by
    intro v
    by_cases hv : v = c
    · rw [if_pos hv, if_neg (by rw [hv]; exact G.irrefl), if_neg (fun h => h.1 hv)]
    · by_cases ha : G.Adj c v
      · rw [if_neg hv, if_pos ha, if_neg (fun h => h.2 ha)]
      · rw [if_neg hv, if_neg ha, if_pos ⟨hv, ha⟩]
  calc Fintype.card α = ∑ _v : α, (1 : ℕ) := by simp
    _ = ∑ v : α, ((if v = c then 1 else 0) + (if G.Adj c v then 1 else 0) +
          (if v ≠ c ∧ ¬ G.Adj c v then 1 else 0)) := Finset.sum_congr rfl (fun v _ => hpt v)
    _ = 1 + (L1f G c).card + (L2f G c).card := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
            if_pos (Finset.mem_univ c), Finset.sum_boole, Finset.sum_boole]
          simp [L1f, L2f]

/-- **Claim A.** C4-free, connected, a vertex c with every vertex within distance 2, and no induced
path on 5 vertices: the neighbourhood independence numbers sum to at most 2n. -/
theorem sum_le_two_mul (hconn : G.Connected) (hC4 : ¬ HasC4 G) (c : α)
    (hc : ∀ v, G.dist c v ≤ 2) (hP : path G ≤ 4) :
    ∑ v, indepNeighborsCard G v ≤ 2 * Fintype.card α := by
  have hpt : ∀ v, indepNeighborsCard G v ≤ (if v = c then (L1f G c).card else 0) +
      (if G.Adj c v then 1 + (R1f G c v).card else 0) +
      (if v ≠ c ∧ ¬ G.Adj c v then 1 + (R2f G c v).card else 0) := by
    intro v
    by_cases hv : v = c
    · rw [if_pos hv, if_neg (by rw [hv]; exact G.irrefl), if_neg (fun h => h.1 hv)]
      rw [hv]
      have := bound_c (G := G) c
      omega
    · by_cases ha : G.Adj c v
      · rw [if_neg hv, if_pos ha, if_neg (fun h => h.2 ha)]
        have := bound_L1 hC4 ha
        omega
      · rw [if_neg hv, if_neg ha, if_pos ⟨hv, ha⟩]
        have := bound_L2 hconn hC4 hc hv ha
        omega
  have hsum := Finset.sum_le_sum (fun v (_ : v ∈ (Finset.univ : Finset α)) => hpt v)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
    if_pos (Finset.mem_univ c), ← Finset.sum_filter, ← Finset.sum_filter] at hsum
  change ∑ v, indepNeighborsCard G v ≤ (L1f G c).card + ∑ v ∈ L1f G c, (1 + (R1f G c v).card) +
    ∑ v ∈ L2f G c, (1 + (R2f G c v).card) at hsum
  have s1 : ∑ v ∈ L1f G c, (1 + (R1f G c v).card) = (L1f G c).card + (L2f G c).card := by
    rw [Finset.sum_add_distrib, sum_R1 hconn hC4 hc, Finset.sum_const, smul_eq_mul, mul_one]
  have s2 : ∑ v ∈ L2f G c, (1 + (R2f G c v).card) ≤ (L2f G c).card + 2 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    have := sum_R2 hconn hC4 hP hc
    omega
  have hcard := card_split (G := G) c
  omega

theorem l_le_two_of_noP5 [Nonempty α] (hconn : G.Connected) (hC4 : ¬ HasC4 G) (c : α)
    (hc : ∀ v, G.dist c v ≤ 2) (hP : path G ≤ 4) : l G ≤ 2 := by
  have := l_le_of_sum_le G 2 (sum_le_two_mul hconn hC4 c hc hP)
  push_cast at this
  exact this

end ClaimA

/-- **WOWII 133 for radius 2 whenever l(G) ≤ 3**, against the repo's own statement. -/
theorem conjecture133_of_radius_two_l_le_three [Nontrivial α] (G : SimpleGraph α)
    [DecidableRel G.Adj] (h : G.Connected) (hr : G.radius.toNat = 2) (hl : l G ≤ 3) :
    let rad := G.radius.toNat
    let hasC4 := ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
    let cC4 : ℕ := if hasC4 then 0 else 1
    (rad : ℝ) + l G ^ cC4 ≤ (path G : ℝ) := by
  show Stmt G
  apply stmt_of_C4free G h
  intro hC4
  rw [hr]
  push_cast
  obtain ⟨c, hc⟩ := G.exists_eccent_eq_radius
  have hrad2 : G.radius = 2 := by
    have hne : G.radius ≠ ⊤ := G.radius_ne_top_iff.mpr h
    rw [← ENat.natCast_toNat hne, hr]
    norm_cast
  have hdist : ∀ v, G.dist c v ≤ 2 := by
    intro v
    have h1 : G.edist c v ≤ G.eccent c := G.edist_le_eccent
    rw [hc, hrad2, ← (h.preconnected c v).coe_dist_eq_edist] at h1
    exact_mod_cast h1
  have h4 := four_le_path_of_C4free_radius G h hC4 (by omega)
  by_cases hP : path G ≤ 4
  · have hl2 := l_le_two_of_noP5 h hC4 c hdist hP
    have : (4 : ℝ) ≤ path G := by exact_mod_cast h4
    linarith
  · have : (5 : ℝ) ≤ path G := by exact_mod_cast (show 5 ≤ path G by omega)
    linarith

/-- **Everything known tonight, one statement.** WOWII 133 holds for a connected graph G whenever
rad(G) = 1, or l(G) ≤ 2, or (rad(G) = 2 and l(G) ≤ 3), or l(G) ≤ rad(G) − 1. -/
theorem conjecture133_of_known [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected)
    (hs : G.radius.toNat = 1 ∨ l G ≤ 2 ∨ (G.radius.toNat = 2 ∧ l G ≤ 3) ∨
      l G ≤ (G.radius.toNat : ℝ) - 1) :
    let rad := G.radius.toNat
    let hasC4 := ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
    let cC4 : ℕ := if hasC4 then 0 else 1
    (rad : ℝ) + l G ^ cC4 ≤ (path G : ℝ) := by
  rcases hs with h1 | h2 | ⟨h3, h3'⟩ | h4
  · exact conjecture133_of_radius_one G h h1
  · exact conjecture133_of_l_le_two G h h2
  · exact conjecture133_of_radius_two_l_le_three G h h3 h3'
  · exact LeanHuntESS133.conjecture133_of_l_le_rad_sub_one G h h4

end LeanHuntSmall

#print axioms LeanHuntESS.erdos_saks_sos
#print axioms LeanHuntESS133.conjecture133_of_l_le_rad_sub_one
#print axioms LeanHuntSmall.four_le_path_of_C4free_radius
#print axioms LeanHuntSmall.conjecture133_of_radius_one
#print axioms LeanHuntSmall.conjecture133_of_l_le_two
#print axioms LeanHuntSmall.cross_same
#print axioms LeanHuntSmall.sum_le_two_mul
#print axioms LeanHuntSmall.l_le_two_of_noP5
#print axioms LeanHuntSmall.conjecture133_of_radius_two_l_le_three
#print axioms LeanHuntSmall.conjecture133_of_known
