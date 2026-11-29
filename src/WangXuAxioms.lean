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

/-! ## Session 2 (2026-11-22): bridge to Wang–Xu's axiom statement
Their definitions are copied verbatim from neardws/induced-paths-without-4-cycles
(lean/InducedPaths/Defs.lean, main at fetch 2026-11-22): inducedPathOrder G := sSup {n | pathGraph n ⊴ G},
radiusNat G := G.radius.toNat. Their axiom (lean/InducedPaths/Axioms.lean, line 41):
  axiom erdos_saks_sos {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (h : G.Connected) :
      2 * radiusNat G ≤ inducedPathOrder G + 1
-/

namespace LeanHuntWX

open scoped SimpleGraph

noncomputable def inducedPathOrder {V : Type*} (G : SimpleGraph V) : ℕ :=
  sSup {n | pathGraph n ⊴ G}

noncomputable def radiusNat {V : Type*} (G : SimpleGraph V) : ℕ := G.radius.toNat

/-- A repo-style induced path list gives an induced copy of pathGraph. -/
lemma pathGraph_isIndContained_of_isInducedPath {V : Type*} {G : SimpleGraph V} (l : List V)
    (hl : G.isInducedPath l) : pathGraph l.length ⊴ G := by
  have hinj : Function.Injective (fun i : Fin l.length => l.get i) :=
    List.nodup_iff_injective_get.mp hl.1
  refine ⟨⟨⟨fun i => l.get i, hinj⟩, ?_⟩⟩
  intro a b
  simp only [Function.Embedding.coeFn_mk, pathGraph_adj]
  exact hl.2 a b

/-- inducedPathOrder is at least the length of any induced path list. -/
lemma length_le_inducedPathOrder {V : Type*} [Fintype V] {G : SimpleGraph V} (l : List V)
    (hl : G.isInducedPath l) : l.length ≤ inducedPathOrder G := by
  apply le_csSup
  · refine ⟨Fintype.card V, ?_⟩
    rintro n ⟨f⟩
    have := Fintype.card_le_of_injective f f.injective
    simpa using this
  · exact pathGraph_isIndContained_of_isInducedPath l hl

/-- **Wang–Xu's erdos_saks_sos axiom, proved** (their exact statement, their definitions). -/
theorem erdos_saks_sos {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (h : G.Connected) :
    2 * radiusNat G ≤ inducedPathOrder G + 1 := by
  obtain ⟨l, hl, hlen⟩ := LeanHuntESS.ess_radGe _ G rfl h G.radius.toNat (by
    intro y
    obtain ⟨x, hx⟩ := G.exists_edist_eq_eccent_of_finite y
    refine ⟨x, ?_⟩
    have h1 : G.radius ≤ G.eccent y := G.radius_le_eccent
    rw [← hx, ← (h.preconnected y x).coe_dist_eq_edist] at h1
    have := ENat.toNat_le_toNat h1 (ENat.natCast_ne_top _)
    simpa using this)
  have hk := length_le_inducedPathOrder l hl
  unfold radiusNat
  omega

end LeanHuntWX

/-! ## Seinsche (session 3, 2026-11-25) -/
namespace LeanHuntSeinsche

/-- Wang–Xu's definition (lean/InducedPaths/Defs.lean), copied verbatim. -/
def IsPkFree {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop := ¬ pathGraph k ⊴ G

variable {V : Type*}

/-- Four vertices forming an induced path give an induced copy of `pathGraph 4`. -/
lemma p4_of {G : SimpleGraph V} {a b c d : V} (hab : G.Adj a b) (hbc : G.Adj b c)
    (hcd : G.Adj c d) (nac : ¬ G.Adj a c) (nad : ¬ G.Adj a d) (nbd : ¬ G.Adj b d) :
    pathGraph 4 ⊴ G := by
  have h1 : a ≠ b := G.ne_of_adj hab
  have h2 : b ≠ c := G.ne_of_adj hbc
  have h3 : c ≠ d := G.ne_of_adj hcd
  have h4 : a ≠ c := by intro h; rw [h] at nad; exact nad hcd
  have h5 : b ≠ d := by intro h; rw [h] at hab; exact nad hab
  have h6 : a ≠ d := by intro h; rw [h] at nac; exact nac hcd.symm
  have nca : ¬ G.Adj c a := fun h => nac h.symm
  have nda : ¬ G.Adj d a := fun h => nad h.symm
  have ndb : ¬ G.Adj d b := fun h => nbd h.symm
  let f : Fin 4 → V := ![a, b, c, d]
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [f, h1, h2, h3, h4, h5, h6, h1.symm, h2.symm, h3.symm, h4.symm, h5.symm,
        h6.symm] at hij ⊢
  have hrel : ∀ i j : Fin 4, G.Adj (f i) (f j) ↔ (pathGraph 4).Adj i j := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [f, pathGraph_adj, hab, hbc, hcd, hab.symm, hbc.symm, hcd.symm, nac, nad, nbd,
        nca, nda, ndb]
  exact ⟨{ toFun := f, inj' := hinj, map_rel_iff' := fun {i j} => hrel i j }⟩

/-- P4 is self-complementary: an induced P4 in the complement gives one in the graph. -/
lemma p4_of_compl {G : SimpleGraph V} (h : pathGraph 4 ⊴ Gᶜ) : pathGraph 4 ⊴ G := by
  obtain ⟨f⟩ := h
  have adj : ∀ i j : Fin 4, Gᶜ.Adj (f i) (f j) ↔ (pathGraph 4).Adj i j :=
    fun i j => f.map_rel_iff
  have gadj : ∀ i j : Fin 4, i ≠ j → ¬ (pathGraph 4).Adj i j → G.Adj (f i) (f j) := by
    intro i j hij hn
    by_contra hg
    exact hn ((adj i j).mp ((compl_adj G _ _).mpr ⟨fun e => hij (f.injective e), hg⟩))
  have gnadj : ∀ i j : Fin 4, (pathGraph 4).Adj i j → ¬ G.Adj (f i) (f j) := by
    intro i j hp hg
    exact ((compl_adj G _ _).mp ((adj i j).mpr hp)).2 hg
  -- in G the path is f 2 − f 0 − f 3 − f 1
  exact p4_of (gadj 2 0 (by decide) (by simp [pathGraph_adj]))
    (gadj 0 3 (by decide) (by simp [pathGraph_adj]))
    (gadj 3 1 (by decide) (by simp [pathGraph_adj]))
    (gnadj 2 3 (by simp [pathGraph_adj])) (gnadj 2 1 (by simp [pathGraph_adj]))
    (gnadj 0 1 (by simp [pathGraph_adj]))

/-- A vertex with no neighbours, and another vertex, make the graph disconnected. -/
lemma not_connected_of_isolated {K : SimpleGraph V} {v w : V} (hvw : v ≠ w)
    (hiso : ∀ x, ¬ K.Adj v x) : ¬ K.Connected := by
  intro hc
  obtain ⟨p⟩ := hc.preconnected v w
  cases p with
  | nil => exact hvw rfl
  | cons h _ => exact hiso _ h

/-- Along a walk from a vertex outside P to a vertex in P there is an edge leaving P's
complement. -/
lemma exists_switch {K : SimpleGraph V} (P : V → Prop) : ∀ {a b : V} (p : K.Walk a b),
    ¬ P a → P b → ∃ x y, K.Adj x y ∧ ¬ P x ∧ P y := by
  intro a b p
  induction p with
  | nil => intro ha hb; exact absurd hb ha
  | @cons x y z h p ih =>
    intro hx hz
    by_cases hy : P y
    · exact ⟨x, y, h, hx, hy⟩
    · exact ih hy hz

/-- A walk from a ≠ v to v: the vertex just before v is a neighbour of v, reachable from a
inside G − v. -/
lemma exists_last_before {G : SimpleGraph V} {v : V} : ∀ {a b : V} (p : G.Walk a b), b = v →
    ∀ ha : a ≠ v, ∃ u : ({v}ᶜ : Set V), G.Adj u.val v ∧
      (G.induce ({v}ᶜ : Set V)).Reachable ⟨a, Set.mem_compl_singleton_iff.mpr ha⟩ u := by
  intro a b p
  induction p with
  | nil => intro hb ha; exact absurd hb ha
  | @cons x y z h p ih =>
    intro hz hx
    by_cases hy : y = v
    · exact ⟨⟨x, Set.mem_compl_singleton_iff.mpr hx⟩, show G.Adj x v from hy ▸ h, Reachable.refl _⟩
    · obtain ⟨u, hu, hr⟩ := ih hz hy
      refine ⟨u, hu, ?_⟩
      have hxy : (G.induce ({v}ᶜ : Set V)).Adj ⟨x, Set.mem_compl_singleton_iff.mpr hx⟩
          ⟨y, Set.mem_compl_singleton_iff.mpr hy⟩ := by
        simpa using h
      exact hxy.reachable.trans hr

/-- **Main step.** G connected and P4-free, G − v not preconnected ⇒ v is adjacent to every
other vertex. -/
lemma adj_all_of_split {G : SimpleGraph V} (hp : IsPkFree G 4) (v : V) (hG : G.Connected)
    (hH : ¬ (G.induce ({v}ᶜ : Set V)).Preconnected) : ∀ w, w ≠ v → G.Adj v w := by
  intro w hwv
  by_contra hvw
  obtain ⟨pw⟩ := hG.preconnected w v
  obtain ⟨uw, huw, hrw⟩ := exists_last_before pw rfl hwv
  obtain ⟨q⟩ := hrw
  obtain ⟨w', u, hw'u, hw', hu⟩ :=
    exists_switch (fun x : ({v}ᶜ : Set V) => G.Adj v x.val) q hvw huw.symm
  have hex : ∃ s : ({v}ᶜ : Set V), ¬ (G.induce ({v}ᶜ : Set V)).Reachable w' s := by
    by_contra hall
    push Not at hall
    exact hH (fun s t => (hall s).symm.trans (hall t))
  obtain ⟨s, hs⟩ := hex
  obtain ⟨ps⟩ := hG.preconnected s.val v
  obtain ⟨y, hyv, hrs⟩ := exists_last_before ps rfl (Set.mem_compl_singleton_iff.mp s.2)
  have hy : ¬ (G.induce ({v}ᶜ : Set V)).Reachable w' y := fun h => hs (h.trans hrs.symm)
  have hyu : ¬ (G.induce ({v}ᶜ : Set V)).Reachable u y := fun h => hy (hw'u.reachable.trans h)
  apply hp
  apply p4_of (a := w'.val) (b := u.val) (c := v) (d := y.val)
  · simpa using hw'u
  · exact hu.symm
  · exact hyv.symm
  · exact fun h => hw' h.symm
  · intro h
    exact hy (Adj.reachable (by simpa using h))
  · intro h
    exact hyu (Adj.reachable (by simpa using h))

lemma compl_induce (G : SimpleGraph V) (s : Set V) : (G.induce s)ᶜ = Gᶜ.induce s := by
  ext a b
  simp [compl_adj, Subtype.ext_iff]

universe u

theorem seinsche_aux : ∀ (n : ℕ) {W : Type u} [Fintype W] (G : SimpleGraph W),
    Fintype.card W = n → 2 ≤ n → IsPkFree G 4 → ¬ G.Connected ∨ ¬ Gᶜ.Connected := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro W _ G hn h2 hp
  classical
  by_cases hn2 : n = 2
  · obtain ⟨a, b, hab⟩ : ∃ a b : W, a ≠ b := Fintype.exists_pair_of_one_lt_card (by omega)
    have hall : ∀ x : W, x = a ∨ x = b := by
      intro x
      by_contra hx
      push Not at hx
      have := Fintype.two_lt_card_iff.mpr ⟨a, b, x, hab, hx.1.symm, hx.2.symm⟩
      omega
    by_cases hadj : G.Adj a b
    · right
      apply not_connected_of_isolated hab
      intro x hx
      rw [compl_adj] at hx
      rcases hall x with rfl | rfl
      · exact hx.1 rfl
      · exact hx.2 hadj
    · left
      apply not_connected_of_isolated hab
      intro x hx
      rcases hall x with rfl | rfl
      · exact G.irrefl hx
      · exact hadj hx
  · have h3 : 3 ≤ Fintype.card W := by omega
    have hnt : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨v⟩ : Nonempty W := inferInstance
    have hcard : Fintype.card ({v}ᶜ : Set W) < n := by
      rw [← hn]
      exact Fintype.card_subtype_lt (p := fun a => a ∈ ({v}ᶜ : Set W)) (x := v) (by simp)
    have hcard2 : 2 ≤ Fintype.card ({v}ᶜ : Set W) := by
      obtain ⟨a, b, c, hab, hac, hbc⟩ := Fintype.two_lt_card_iff.mp (show 2 < Fintype.card W by omega)
      apply Fintype.one_lt_card_iff.mpr
      by_cases hav : a = v
      · exact ⟨⟨b, by simp; intro e; exact hab (hav.trans e.symm)⟩,
          ⟨c, by simp; intro e; exact hac (hav.trans e.symm)⟩, fun e => hbc (congrArg Subtype.val e)⟩
      · by_cases hbv : b = v
        · exact ⟨⟨a, by simpa using hav⟩, ⟨c, by simp; intro e; exact hbc (hbv.trans e.symm)⟩,
            fun e => hac (congrArg Subtype.val e)⟩
        · exact ⟨⟨a, by simpa using hav⟩, ⟨b, by simpa using hbv⟩,
            fun e => hab (congrArg Subtype.val e)⟩
    have hne : Nonempty ({v}ᶜ : Set W) := by
      obtain ⟨x, _⟩ := Fintype.one_lt_card_iff.mp (show 1 < Fintype.card ({v}ᶜ : Set W) by omega)
      exact ⟨x⟩
    have hpH : IsPkFree (G.induce ({v}ᶜ : Set W)) 4 :=
      fun ⟨f⟩ => hp ⟨f.trans (Embedding.induce _)⟩
    obtain ⟨w, hw⟩ := exists_ne v
    rcases ih _ hcard (G.induce ({v}ᶜ : Set W)) rfl hcard2 hpH with hH | hH
    · by_cases hG : G.Connected
      · right
        have hall := adj_all_of_split hp v hG
          (fun hpre => hH (connected_iff _ |>.mpr ⟨hpre, hne⟩))
        apply not_connected_of_isolated hw.symm
        intro x hx
        rw [compl_adj] at hx
        exact hx.2 (hall x (fun e => hx.1 e.symm))
      · left
        exact hG
    · have hpc : IsPkFree Gᶜ 4 := fun h => hp (p4_of_compl h)
      rw [compl_induce] at hH
      by_cases hGc : Gᶜ.Connected
      · left
        have hall := adj_all_of_split hpc v hGc
          (fun hpre => hH (connected_iff _ |>.mpr ⟨hpre, hne⟩))
        apply not_connected_of_isolated hw.symm
        intro x hx
        have := hall x (G.ne_of_adj hx).symm
        rw [compl_adj] at this
        exact this.2 hx
      · right
        exact hGc

/-- **Seinsche (1974)**, in Wang–Xu's exact statement shape (their axiom `seinsche`). -/
theorem seinsche {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hcard : 2 ≤ Fintype.card V) (hp : IsPkFree G 4) :
    ¬ G.Connected ∨ ¬ Gᶜ.Connected :=
  seinsche_aux _ G rfl hcard hp

end LeanHuntSeinsche

/-! ## Karthick–Maffray C5 lemma as stated by Wang–Xu (session 3, 2026-11-25) -/
namespace LeanHuntKM

variable {V : Type*}

/-- Wang–Xu's definition (lean/InducedPaths/Defs.lean), copied verbatim. -/
def IsPkFree (G : SimpleGraph V) (k : ℕ) : Prop := ¬ pathGraph k ⊴ G

/-- Vertices outside the image of an embedded 5-cycle. -/
def outsideCycle (c : Fin 5 → V) : Set V :=
  {v | ∀ i, c i ≠ v}

/-- Neighbourhood of `v` on the embedded 5-cycle, as a set of indices. -/
def cycleTrace (G : SimpleGraph V) (c : Fin 5 → V) (v : V) : Set (Fin 5) :=
  {i | G.Adj v (c i)}

/-- `Wᵢ` in Lemma 2.9: vertices outside `C` whose trace is exactly `{cᵢ}`. -/
def kmW (G : SimpleGraph V) (c : Fin 5 → V) (i : Fin 5) : Set V :=
  {v | v ∈ outsideCycle c ∧ cycleTrace G c v = {i}}

/-- `X_{i,i+1}` in Lemma 2.9: vertices outside `C` whose trace is exactly `{cᵢ, cᵢ₊₁}`. -/
def kmX (G : SimpleGraph V) (c : Fin 5 → V) (i : Fin 5) : Set V :=
  {v | v ∈ outsideCycle c ∧ cycleTrace G c v = {i, i + 1}}

variable {G : SimpleGraph V}

/-- The repo's isInducedPath gives an induced copy of pathGraph (copied from ESSWangXu.lean). -/
lemma pathGraph_isIndContained_of_isInducedPath (l : List V)
    (hl : G.isInducedPath l) : pathGraph l.length ⊴ G := by
  have hinj : Function.Injective (fun i : Fin l.length => l.get i) :=
    List.nodup_iff_injective_get.mp hl.1
  refine ⟨⟨⟨fun i => l.get i, hinj⟩, ?_⟩⟩
  intro a b
  simp only [Function.Embedding.coeFn_mk, pathGraph_adj]
  exact hl.2 a b

/-- An explicit induced path on six vertices (copied from ClaimBDev.lean, no Fintype). -/
lemma isInducedPath_six {a b c d e f : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hde : G.Adj d e) (hef : G.Adj e f)
    (nac : ¬ G.Adj a c) (nad : ¬ G.Adj a d) (nae : ¬ G.Adj a e) (naf : ¬ G.Adj a f)
    (nbd : ¬ G.Adj b d) (nbe : ¬ G.Adj b e) (nbf : ¬ G.Adj b f)
    (nce : ¬ G.Adj c e) (ncf : ¬ G.Adj c f) (ndf : ¬ G.Adj d f) :
    G.isInducedPath [a, b, c, d, e, f] := by
  have h1 : a ≠ b := G.ne_of_adj hab
  have h2 : b ≠ c := G.ne_of_adj hbc
  have h3 : c ≠ d := G.ne_of_adj hcd
  have h4 : d ≠ e := G.ne_of_adj hde
  have h4' : e ≠ f := G.ne_of_adj hef
  have h5 : a ≠ c := by intro h; rw [h] at nad; exact nad hcd
  have h6 : a ≠ d := by intro h; rw [h] at nac; exact nac hcd.symm
  have h7 : a ≠ e := by intro h; rw [h] at nad; exact nad hde.symm
  have h8 : a ≠ f := by intro h; rw [h] at nae; exact nae hef.symm
  have h9 : b ≠ d := by intro h; rw [h] at nbe; exact nbe hde
  have h10 : b ≠ e := by intro h; rw [h] at nbd; exact nbd hde.symm
  have h11 : b ≠ f := by intro h; rw [h] at nbe; exact nbe hef.symm
  have h12 : c ≠ e := by intro h; rw [h] at ncf; exact ncf hef
  have h13 : c ≠ f := by intro h; rw [h] at nce; exact nce hef.symm
  have h14 : d ≠ f := by intro h; rw [h] at hcd; exact ncf hcd
  have nca : ¬ G.Adj c a := fun h => nac h.symm
  have nda : ¬ G.Adj d a := fun h => nad h.symm
  have nea : ¬ G.Adj e a := fun h => nae h.symm
  have nfa : ¬ G.Adj f a := fun h => naf h.symm
  have ndb : ¬ G.Adj d b := fun h => nbd h.symm
  have neb : ¬ G.Adj e b := fun h => nbe h.symm
  have nfb : ¬ G.Adj f b := fun h => nbf h.symm
  have nec : ¬ G.Adj e c := fun h => nce h.symm
  have nfc : ¬ G.Adj f c := fun h => ncf h.symm
  have nfd : ¬ G.Adj f d := fun h => ndf h.symm
  refine ⟨?_, ?_⟩
  · simp [h1, h2, h3, h4, h4', h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [hab, hbc, hcd, hde, hef, hab.symm, hbc.symm, hcd.symm, hde.symm, hef.symm,
        nac, nad, nae, naf, nbd, nbe, nbf, nce, ncf, ndf,
        nca, nda, nea, nfa, ndb, neb, nfb, nec, nfc, nfd]

/-- Injectivity from an adjacency-reflecting map, when distinct vertices of the pattern graph
are adjacent or separated by a neighbour. -/
lemma inj_of_rel {n : ℕ} {H : SimpleGraph (Fin n)} (f : Fin n → V)
    (hrel : ∀ i j, G.Adj (f i) (f j) ↔ H.Adj i j)
    (hsep : ∀ i j, i ≠ j → H.Adj i j ∨ ∃ k, H.Adj i k ∧ ¬ H.Adj j k) :
    Function.Injective f := by
  intro i j hij
  by_contra hne
  rcases hsep i j hne with h | ⟨k, hik, hjk⟩
  · have := (hrel i j).mpr h
    rw [hij] at this
    exact G.irrefl this
  · have h1 := (hrel i k).mpr hik
    rw [hij] at h1
    exact hjk ((hrel j k).mp h1)

/-- An explicit induced 6-cycle v0 v1 v2 v3 v4 v5. -/
lemma c6_of {v0 v1 v2 v3 v4 v5 : V}
    (e01 : G.Adj v0 v1) (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3) (e34 : G.Adj v3 v4)
    (e45 : G.Adj v4 v5) (e50 : G.Adj v5 v0)
    (n02 : ¬ G.Adj v0 v2) (n03 : ¬ G.Adj v0 v3) (n04 : ¬ G.Adj v0 v4)
    (n13 : ¬ G.Adj v1 v3) (n14 : ¬ G.Adj v1 v4) (n15 : ¬ G.Adj v1 v5)
    (n24 : ¬ G.Adj v2 v4) (n25 : ¬ G.Adj v2 v5) (n35 : ¬ G.Adj v3 v5) :
    cycleGraph 6 ⊴ G := by
  have m20 : ¬ G.Adj v2 v0 := fun h => n02 h.symm
  have m30 : ¬ G.Adj v3 v0 := fun h => n03 h.symm
  have m40 : ¬ G.Adj v4 v0 := fun h => n04 h.symm
  have m31 : ¬ G.Adj v3 v1 := fun h => n13 h.symm
  have m41 : ¬ G.Adj v4 v1 := fun h => n14 h.symm
  have m51 : ¬ G.Adj v5 v1 := fun h => n15 h.symm
  have m42 : ¬ G.Adj v4 v2 := fun h => n24 h.symm
  have m52 : ¬ G.Adj v5 v2 := fun h => n25 h.symm
  have m53 : ¬ G.Adj v5 v3 := fun h => n35 h.symm
  let f : Fin 6 → V := ![v0, v1, v2, v3, v4, v5]
  have hrel : ∀ i j : Fin 6, G.Adj (f i) (f j) ↔ (cycleGraph 6).Adj i j := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp +decide [f, e01, e12, e23, e34, e45, e50, e01.symm, e12.symm,
        e23.symm, e34.symm, e45.symm, e50.symm, n02, n03, n04, n13, n14, n15, n24, n25, n35,
        m20, m30, m40, m31, m41, m51, m42, m52, m53]
  have hsep : ∀ i j : Fin 6, i ≠ j →
      (cycleGraph 6).Adj i j ∨ ∃ k, (cycleGraph 6).Adj i k ∧ ¬ (cycleGraph 6).Adj j k := by
    simp only [cycleGraph_adj]
    decide
  exact ⟨{ toFun := f, inj' := inj_of_rel f hrel hsep, map_rel_iff' := fun {i j} => hrel i j }⟩

/-- **The local lemma.** On an induced path b2 b3 b4 b0 of a C5 (the facts used below), a vertex u
seeing b0 but none of b2, b3, b4, and a vertex u' seeing b2 but none of b0, b3, b4, give an
induced C6 or an induced P6. -/
lemma c6_or_p6 {b0 b2 b3 b4 u u' : V}
    (h23 : G.Adj b2 b3) (h34 : G.Adj b3 b4) (h40 : G.Adj b4 b0)
    (n02 : ¬ G.Adj b0 b2) (n24 : ¬ G.Adj b2 b4) (n30 : ¬ G.Adj b3 b0)
    (hu0 : G.Adj u b0) (nu2 : ¬ G.Adj u b2) (nu3 : ¬ G.Adj u b3) (nu4 : ¬ G.Adj u b4)
    (hu'2 : G.Adj u' b2) (nu'0 : ¬ G.Adj u' b0) (nu'3 : ¬ G.Adj u' b3) (nu'4 : ¬ G.Adj u' b4) :
    cycleGraph 6 ⊴ G ∨ pathGraph 6 ⊴ G := by
  by_cases huu : G.Adj u u'
  · left
    exact c6_of huu hu'2 h23 h34 h40 hu0.symm nu2 nu3 nu4 nu'3 nu'4 nu'0 n24
      (fun h => n02 h.symm) n30
  · right
    have := pathGraph_isIndContained_of_isInducedPath _
      (isInducedPath_six hu0 h40.symm h34.symm h23.symm hu'2.symm nu4 nu3 nu2 huu
        (fun h => n30 h.symm) n02 (fun h => nu'0 h.symm) (fun h => n24 h.symm)
        (fun h => nu'4 h.symm) (fun h => nu'3 h.symm))
    simpa using this

/-- **Wang–Xu's `karthick_maffray_C5` axiom, proved** (their exact statement, their
definitions). -/
theorem karthick_maffray_C5 {V : Type*} (G : SimpleGraph V)
    (hp : IsPkFree G 6) (hc4 : ¬ cycleGraph 4 ⊴ G) (hc6 : ¬ cycleGraph 6 ⊴ G)
    (c : cycleGraph 5 ↪g G) :
    ∀ i : Fin 5,
      (kmX G c i = ∅ ∨ kmX G c (i + 1) = ∅) ∧
      (kmW G c i = ∅ ∨ kmW G c (i + 2) = ∅) ∧
      (kmX G c i = ∅ ∨ kmW G c (i - 1) ∪ kmW G c (i + 2) = ∅) := by
  intro i
  have bad : ¬ (cycleGraph 6 ⊴ G ∨ pathGraph 6 ⊴ G) := by
    rintro (h | h)
    · exact hc6 h
    · exact hp h
  -- the cycle, read from c i
  have cyc : ∀ a b : Fin 5, (G.Adj (c a) (c b) ↔ a - b = 1 ∨ b - a = 1) := fun a b => by
    rw [c.map_rel_iff, cycleGraph_adj]
  have h01 : G.Adj (c i) (c (i + 1)) := (cyc _ _).mpr (by fin_cases i <;> decide)
  have h12 : G.Adj (c (i + 1)) (c (i + 2)) := (cyc _ _).mpr (by fin_cases i <;> decide)
  have h23 : G.Adj (c (i + 2)) (c (i + 3)) := (cyc _ _).mpr (by fin_cases i <;> decide)
  have h34 : G.Adj (c (i + 3)) (c (i + 4)) := (cyc _ _).mpr (by fin_cases i <;> decide)
  have h40 : G.Adj (c (i + 4)) (c i) := (cyc _ _).mpr (by fin_cases i <;> decide)
  have n02 : ¬ G.Adj (c i) (c (i + 2)) := fun h => by
    have := (cyc _ _).mp h; revert this; fin_cases i <;> decide
  have n13 : ¬ G.Adj (c (i + 1)) (c (i + 3)) := fun h => by
    have := (cyc _ _).mp h; revert this; fin_cases i <;> decide
  have n24 : ¬ G.Adj (c (i + 2)) (c (i + 4)) := fun h => by
    have := (cyc _ _).mp h; revert this; fin_cases i <;> decide
  have n30 : ¬ G.Adj (c (i + 3)) (c i) := fun h => by
    have := (cyc _ _).mp h; revert this; fin_cases i <;> decide
  have n41 : ¬ G.Adj (c (i + 4)) (c (i + 1)) := fun h => by
    have := (cyc _ _).mp h; revert this; fin_cases i <;> decide
  -- traces
  have trW : ∀ {v : V} {j : Fin 5}, v ∈ kmW G c j → ∀ m, (G.Adj v (c m) ↔ m = j) := by
    intro v j hv m
    have := Set.ext_iff.mp hv.2 m
    simpa [cycleTrace] using this
  have trX : ∀ {v : V} {j : Fin 5}, v ∈ kmX G c j → ∀ m,
      (G.Adj v (c m) ↔ m = j ∨ m = j + 1) := by
    intro v j hv m
    have := Set.ext_iff.mp hv.2 m
    simpa [cycleTrace] using this
  refine ⟨?_, ?_, ?_⟩
  · -- X_i and X_{i+1}: u = x ∈ X_i on b = (c i, -, c(i+2), c(i+3), c(i+4)), u' = x' ∈ X_{i+1}
    by_contra h
    push Not at h
    obtain ⟨x, hx⟩ := h.1
    obtain ⟨x', hx'⟩ := h.2
    have tx := trX hx
    have tx' := trX hx'
    exact bad (c6_or_p6 h23 h34 h40 n02 n24 n30
      ((tx _).mpr (Or.inl rfl))
      (fun e => by have := (tx _).mp e; revert this; fin_cases i <;> decide)
      (fun e => by have := (tx _).mp e; revert this; fin_cases i <;> decide)
      (fun e => by have := (tx _).mp e; revert this; fin_cases i <;> decide)
      ((tx' _).mpr (Or.inr (by fin_cases i <;> decide)))
      (fun e => by have := (tx' _).mp e; revert this; fin_cases i <;> decide)
      (fun e => by have := (tx' _).mp e; revert this; fin_cases i <;> decide)
      (fun e => by have := (tx' _).mp e; revert this; fin_cases i <;> decide))
  · -- W_i and W_{i+2}
    by_contra h
    push Not at h
    obtain ⟨w, hw⟩ := h.1
    obtain ⟨w', hw'⟩ := h.2
    have tw := trW hw
    have tw' := trW hw'
    exact bad (c6_or_p6 h23 h34 h40 n02 n24 n30
      ((tw _).mpr rfl)
      (fun e => by have := (tw _).mp e; revert this; fin_cases i <;> decide)
      (fun e => by have := (tw _).mp e; revert this; fin_cases i <;> decide)
      (fun e => by have := (tw _).mp e; revert this; fin_cases i <;> decide)
      ((tw' _).mpr rfl)
      (fun e => by have := (tw' _).mp e; revert this; fin_cases i <;> decide)
      (fun e => by have := (tw' _).mp e; revert this; fin_cases i <;> decide)
      (fun e => by have := (tw' _).mp e; revert this; fin_cases i <;> decide))
  · -- X_i and W_{i-1} ∪ W_{i+2}
    by_contra h
    push Not at h
    obtain ⟨x, hx⟩ := h.1
    obtain ⟨w, hw⟩ := h.2
    have tx := trX hx
    rcases hw with hw | hw
    · -- w ∈ W_{i-1}: reflect, b = (c(i+1), -, c(i+4), c(i+3), c(i+2))
      have tw := trW hw
      exact bad (c6_or_p6 (b0 := c (i + 1)) (b2 := c (i + 4)) (b3 := c (i + 3))
        (b4 := c (i + 2)) h34.symm h23.symm h12.symm (fun e => n41 e.symm) (fun e => n24 e.symm)
        (fun e => n13 e.symm)
        ((tx _).mpr (Or.inr rfl))
        (fun e => by have := (tx _).mp e; revert this; fin_cases i <;> decide)
        (fun e => by have := (tx _).mp e; revert this; fin_cases i <;> decide)
        (fun e => by have := (tx _).mp e; revert this; fin_cases i <;> decide)
        ((tw _).mpr (by fin_cases i <;> decide))
        (fun e => by have := (tw _).mp e; revert this; fin_cases i <;> decide)
        (fun e => by have := (tw _).mp e; revert this; fin_cases i <;> decide)
        (fun e => by have := (tw _).mp e; revert this; fin_cases i <;> decide))
    · -- w ∈ W_{i+2}
      have tw := trW hw
      exact bad (c6_or_p6 h23 h34 h40 n02 n24 n30
        ((tx _).mpr (Or.inl rfl))
        (fun e => by have := (tx _).mp e; revert this; fin_cases i <;> decide)
        (fun e => by have := (tx _).mp e; revert this; fin_cases i <;> decide)
        (fun e => by have := (tx _).mp e; revert this; fin_cases i <;> decide)
        ((tw _).mpr rfl)
        (fun e => by have := (tw _).mp e; revert this; fin_cases i <;> decide)
        (fun e => by have := (tw _).mp e; revert this; fin_cases i <;> decide)
        (fun e => by have := (tw _).mp e; revert this; fin_cases i <;> decide))

end LeanHuntKM

#print axioms LeanHuntWX.erdos_saks_sos
#print axioms LeanHuntSeinsche.seinsche
#print axioms LeanHuntKM.karthick_maffray_C5
