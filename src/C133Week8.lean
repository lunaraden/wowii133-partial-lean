import LeanHuntNH5.Part12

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

section HubCount5

variable {G : SimpleGraph α} [DecidableRel G.Adj]

/-- **Hub count, threshold 5 (session 6).** C4-free, connected, a centre c with every vertex within
distance 2, and any two second-layer vertices with cross-degree ≥ 5 adjacent: the cross-degrees sum
to at most 4|L2| + 3|L1|. Same proof as `sum_R2_of_NH` (threshold 4). -/
lemma sum_R2_of_NH5 (hconn : G.Connected) (hC4 : ¬ HasC4 G) {c : α} (hc : ∀ v, G.dist c v ≤ 2)
    (hNH : ∀ u ∈ L2f G c, ∀ v ∈ L2f G c, u ≠ v → 5 ≤ (R2f G c u).card →
      5 ≤ (R2f G c v).card → G.Adj u v) :
    ∑ w ∈ L2f G c, (R2f G c w).card ≤ 4 * (L2f G c).card + 3 * (L1f G c).card := by
  set H := (L2f G c).filter (fun w => 5 ≤ (R2f G c w).card) with hHdef
  have hHc : H.card ≤ 3 := by
    apply clique_card_le_three hC4 H
    intro u hu v hv huv
    rw [hHdef, Finset.mem_filter] at hu hv
    exact hNH u hu.1 v hv.1 huv hu.2 hv.2
  have hpt : ∀ w ∈ L2f G c, (R2f G c w).card ≤
      4 + (if 5 ≤ (R2f G c w).card then (L1f G c).card else 0) := by
    intro w hw
    split_ifs with h
    · have := R2_card_add_one_le hconn hC4 hc hw
      omega
    · omega
  have hs := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.sum_filter,
    Finset.sum_const, smul_eq_mul] at hs
  change ∑ w ∈ L2f G c, (R2f G c w).card ≤ (L2f G c).card * 4 + H.card * (L1f G c).card at hs
  have hm : H.card * (L1f G c).card ≤ 3 * (L1f G c).card := Nat.mul_le_mul_right _ hHc
  omega

/-- **S ≤ 6n from NH(5).** Same hypotheses: the neighbourhood independence numbers sum to at most
6n. -/
theorem sum_le_six_mul_of_NH5 (hconn : G.Connected) (hC4 : ¬ HasC4 G) (c : α)
    (hc : ∀ v, G.dist c v ≤ 2)
    (hNH : ∀ u ∈ L2f G c, ∀ v ∈ L2f G c, u ≠ v → 5 ≤ (R2f G c u).card →
      5 ≤ (R2f G c v).card → G.Adj u v) :
    ∑ v, indepNeighborsCard G v ≤ 6 * Fintype.card α := by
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
  have s2 : ∑ v ∈ L2f G c, (1 + (R2f G c v).card) ≤
      (L2f G c).card + (4 * (L2f G c).card + 3 * (L1f G c).card) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    have := sum_R2_of_NH5 hconn hC4 hc hNH
    omega
  have hcard := card_split (G := G) c
  omega

theorem l_le_six_of_NH5 [Nonempty α] (hconn : G.Connected) (hC4 : ¬ HasC4 G) (c : α)
    (hc : ∀ v, G.dist c v ≤ 2)
    (hNH : ∀ u ∈ L2f G c, ∀ v ∈ L2f G c, u ≠ v → 5 ≤ (R2f G c u).card →
      5 ≤ (R2f G c v).card → G.Adj u v) : l G ≤ 6 := by
  have := l_le_of_sum_le G 6 (sum_le_six_mul_of_NH5 hconn hC4 c hc hNH)
  push_cast at this
  exact this

end HubCount5

section NH5Sec

variable {G : SimpleGraph α} [DecidableRel G.Adj]

lemma five_of_card {s : Finset α} (h : 5 ≤ s.card) : ∃ p q r t u, p ∈ s ∧ q ∈ s ∧ r ∈ s ∧ t ∈ s ∧ u ∈ s ∧
    p ≠ q ∧ p ≠ r ∧ p ≠ t ∧ p ≠ u ∧ q ≠ r ∧ q ≠ t ∧ q ≠ u ∧ r ≠ t ∧ r ≠ u ∧ t ≠ u := by
  obtain ⟨p, hp⟩ : s.Nonempty := Finset.card_pos.mp (by omega)
  have h4 : 4 ≤ (s.erase p).card := by rw [Finset.card_erase_of_mem hp]; omega
  obtain ⟨q, r, t, u, hq, hr, ht, hu, hqr, hqt, hqu, hrt, hru, htu⟩ := four_of_card h4
  obtain ⟨hqp, hqs⟩ := Finset.mem_erase.mp hq
  obtain ⟨hrp, hrs⟩ := Finset.mem_erase.mp hr
  obtain ⟨htp, hts⟩ := Finset.mem_erase.mp ht
  obtain ⟨hup, hus⟩ := Finset.mem_erase.mp hu
  exact ⟨p, q, r, t, u, hp, hqs, hrs, hts, hus, Ne.symm hqp, Ne.symm hrp, Ne.symm htp, Ne.symm hup,
    hqr, hqt, hqu, hrt, hru, htu⟩

/-- **NH(5).** C4-free, connected, centre c with every vertex within distance 2, no induced P9:
any two second-layer vertices with cross-degree ≥ 5 are adjacent. Generated by work/gen_wrapK.py. -/
theorem NH5 (hconn : G.Connected) (hC4 : ¬ HasC4 G) (hP : path G ≤ 8) {c : α}
    (hc : ∀ v, G.dist c v ≤ 2) :
    ∀ u ∈ L2f G c, ∀ v ∈ L2f G c, u ≠ v → 5 ≤ (R2f G c u).card →
      5 ≤ (R2f G c v).card → G.Adj u v := by
  intro w1 hw1 w2 hw2 hdw hd1 hd2
  by_contra hww
  obtain ⟨hne_w1, hn_w1⟩ := mem_L2f.mp hw1
  obtain ⟨hne_w2, hn_w2⟩ := mem_L2f.mp hw2
  obtain ⟨x1, hc_x1, hp_w1⟩ := par_exists hconn hc hne_w1 hn_w1
  obtain ⟨x2, hc_x2, hp_w2⟩ := par_exists hconn hc hne_w2 hn_w2
  obtain ⟨a0, a1, a2, a3, a4, ma0, ma1, ma2, ma3, ma4, hda01, hda02, hda03, hda04, hda12, hda13, hda14, hda23, hda24, hda34⟩ :=
    five_of_card hd1
  obtain ⟨b0, b1, b2, b3, b4, mb0, mb1, mb2, mb3, mb4, hdb01, hdb02, hdb03, hdb04, hdb12, hdb13, hdb14, hdb23, hdb24, hdb34⟩ :=
    five_of_card hd2
  obtain ⟨⟨hne_a0, hn_a0⟩, hw_a0, hno_a0⟩ := mem_R2f.mp ma0
  obtain ⟨pa0, hc_pa0, hp_a0⟩ := par_exists hconn hc hne_a0 hn_a0
  obtain ⟨⟨hne_a1, hn_a1⟩, hw_a1, hno_a1⟩ := mem_R2f.mp ma1
  obtain ⟨pa1, hc_pa1, hp_a1⟩ := par_exists hconn hc hne_a1 hn_a1
  obtain ⟨⟨hne_a2, hn_a2⟩, hw_a2, hno_a2⟩ := mem_R2f.mp ma2
  obtain ⟨pa2, hc_pa2, hp_a2⟩ := par_exists hconn hc hne_a2 hn_a2
  obtain ⟨⟨hne_a3, hn_a3⟩, hw_a3, hno_a3⟩ := mem_R2f.mp ma3
  obtain ⟨pa3, hc_pa3, hp_a3⟩ := par_exists hconn hc hne_a3 hn_a3
  obtain ⟨⟨hne_a4, hn_a4⟩, hw_a4, hno_a4⟩ := mem_R2f.mp ma4
  obtain ⟨pa4, hc_pa4, hp_a4⟩ := par_exists hconn hc hne_a4 hn_a4
  obtain ⟨⟨hne_b0, hn_b0⟩, hw_b0, hno_b0⟩ := mem_R2f.mp mb0
  obtain ⟨pb0, hc_pb0, hp_b0⟩ := par_exists hconn hc hne_b0 hn_b0
  obtain ⟨⟨hne_b1, hn_b1⟩, hw_b1, hno_b1⟩ := mem_R2f.mp mb1
  obtain ⟨pb1, hc_pb1, hp_b1⟩ := par_exists hconn hc hne_b1 hn_b1
  obtain ⟨⟨hne_b2, hn_b2⟩, hw_b2, hno_b2⟩ := mem_R2f.mp mb2
  obtain ⟨pb2, hc_pb2, hp_b2⟩ := par_exists hconn hc hne_b2 hn_b2
  obtain ⟨⟨hne_b3, hn_b3⟩, hw_b3, hno_b3⟩ := mem_R2f.mp mb3
  obtain ⟨pb3, hc_pb3, hp_b3⟩ := par_exists hconn hc hne_b3 hn_b3
  obtain ⟨⟨hne_b4, hn_b4⟩, hw_b4, hno_b4⟩ := mem_R2f.mp mb4
  obtain ⟨pb4, hc_pb4, hp_b4⟩ := par_exists hconn hc hne_b4 hn_b4
  exact nh5_local hC4 hP
    (hc_x1 := hc_x1)
    (hc_x2 := hc_x2)
    (hc_pa0 := hc_pa0)
    (hc_pa1 := hc_pa1)
    (hc_pa2 := hc_pa2)
    (hc_pa3 := hc_pa3)
    (hc_pa4 := hc_pa4)
    (hc_pb0 := hc_pb0)
    (hc_pb1 := hc_pb1)
    (hc_pb2 := hc_pb2)
    (hc_pb3 := hc_pb3)
    (hc_pb4 := hc_pb4)
    (hn_w1 := hn_w1)
    (hp_w1 := hp_w1)
    (hne_w1 := hne_w1)
    (hn_w2 := hn_w2)
    (hp_w2 := hp_w2)
    (hne_w2 := hne_w2)
    (hn_a0 := hn_a0)
    (hp_a0 := hp_a0)
    (hne_a0 := hne_a0)
    (hn_a1 := hn_a1)
    (hp_a1 := hp_a1)
    (hne_a1 := hne_a1)
    (hn_a2 := hn_a2)
    (hp_a2 := hp_a2)
    (hne_a2 := hne_a2)
    (hn_a3 := hn_a3)
    (hp_a3 := hp_a3)
    (hne_a3 := hne_a3)
    (hn_a4 := hn_a4)
    (hp_a4 := hp_a4)
    (hne_a4 := hne_a4)
    (hn_b0 := hn_b0)
    (hp_b0 := hp_b0)
    (hne_b0 := hne_b0)
    (hn_b1 := hn_b1)
    (hp_b1 := hp_b1)
    (hne_b1 := hne_b1)
    (hn_b2 := hn_b2)
    (hp_b2 := hp_b2)
    (hne_b2 := hne_b2)
    (hn_b3 := hn_b3)
    (hp_b3 := hp_b3)
    (hne_b3 := hne_b3)
    (hn_b4 := hn_b4)
    (hp_b4 := hp_b4)
    (hne_b4 := hne_b4)
    (hwa0 := hw_a0)
    (hwb0 := hw_b0)
    (hxa0 := (hno_a0 x1 hc_x1 hp_w1))
    (hxb0 := (hno_b0 x2 hc_x2 hp_w2))
    (hpw0 := (fun h => hno_a0 pa0 hc_pa0 h hp_a0))
    (hqw0 := (fun h => hno_b0 pb0 hc_pb0 h hp_b0))
    (hpa01 := (fun h => c4_contra hC4 hw_a0 (hp_a0).symm h (hw_a1).symm (Ne.symm (ne_of_adj_nadj (hc_pa0).symm (fun h2 => hn_w1 h2.symm))) hda01))
    (hpb01 := (fun h => c4_contra hC4 hw_b0 (hp_b0).symm h (hw_b1).symm (Ne.symm (ne_of_adj_nadj (hc_pb0).symm (fun h2 => hn_w2 h2.symm))) hdb01))
    (hda01 := hda01)
    (hdb01 := hdb01)
    (hpa02 := (fun h => c4_contra hC4 hw_a0 (hp_a0).symm h (hw_a2).symm (Ne.symm (ne_of_adj_nadj (hc_pa0).symm (fun h2 => hn_w1 h2.symm))) hda02))
    (hpb02 := (fun h => c4_contra hC4 hw_b0 (hp_b0).symm h (hw_b2).symm (Ne.symm (ne_of_adj_nadj (hc_pb0).symm (fun h2 => hn_w2 h2.symm))) hdb02))
    (hda02 := hda02)
    (hdb02 := hdb02)
    (hpa03 := (fun h => c4_contra hC4 hw_a0 (hp_a0).symm h (hw_a3).symm (Ne.symm (ne_of_adj_nadj (hc_pa0).symm (fun h2 => hn_w1 h2.symm))) hda03))
    (hpb03 := (fun h => c4_contra hC4 hw_b0 (hp_b0).symm h (hw_b3).symm (Ne.symm (ne_of_adj_nadj (hc_pb0).symm (fun h2 => hn_w2 h2.symm))) hdb03))
    (hda03 := hda03)
    (hdb03 := hdb03)
    (hpa04 := (fun h => c4_contra hC4 hw_a0 (hp_a0).symm h (hw_a4).symm (Ne.symm (ne_of_adj_nadj (hc_pa0).symm (fun h2 => hn_w1 h2.symm))) hda04))
    (hpb04 := (fun h => c4_contra hC4 hw_b0 (hp_b0).symm h (hw_b4).symm (Ne.symm (ne_of_adj_nadj (hc_pb0).symm (fun h2 => hn_w2 h2.symm))) hdb04))
    (hda04 := hda04)
    (hdb04 := hdb04)
    (hwa1 := hw_a1)
    (hwb1 := hw_b1)
    (hxa1 := (hno_a1 x1 hc_x1 hp_w1))
    (hxb1 := (hno_b1 x2 hc_x2 hp_w2))
    (hpw1 := (fun h => hno_a1 pa1 hc_pa1 h hp_a1))
    (hqw1 := (fun h => hno_b1 pb1 hc_pb1 h hp_b1))
    (hpa10 := (fun h => c4_contra hC4 hw_a1 (hp_a1).symm h (hw_a0).symm (Ne.symm (ne_of_adj_nadj (hc_pa1).symm (fun h2 => hn_w1 h2.symm))) (Ne.symm hda01)))
    (hpb10 := (fun h => c4_contra hC4 hw_b1 (hp_b1).symm h (hw_b0).symm (Ne.symm (ne_of_adj_nadj (hc_pb1).symm (fun h2 => hn_w2 h2.symm))) (Ne.symm hdb01)))
    (hpa12 := (fun h => c4_contra hC4 hw_a1 (hp_a1).symm h (hw_a2).symm (Ne.symm (ne_of_adj_nadj (hc_pa1).symm (fun h2 => hn_w1 h2.symm))) hda12))
    (hpb12 := (fun h => c4_contra hC4 hw_b1 (hp_b1).symm h (hw_b2).symm (Ne.symm (ne_of_adj_nadj (hc_pb1).symm (fun h2 => hn_w2 h2.symm))) hdb12))
    (hda12 := hda12)
    (hdb12 := hdb12)
    (hpa13 := (fun h => c4_contra hC4 hw_a1 (hp_a1).symm h (hw_a3).symm (Ne.symm (ne_of_adj_nadj (hc_pa1).symm (fun h2 => hn_w1 h2.symm))) hda13))
    (hpb13 := (fun h => c4_contra hC4 hw_b1 (hp_b1).symm h (hw_b3).symm (Ne.symm (ne_of_adj_nadj (hc_pb1).symm (fun h2 => hn_w2 h2.symm))) hdb13))
    (hda13 := hda13)
    (hdb13 := hdb13)
    (hpa14 := (fun h => c4_contra hC4 hw_a1 (hp_a1).symm h (hw_a4).symm (Ne.symm (ne_of_adj_nadj (hc_pa1).symm (fun h2 => hn_w1 h2.symm))) hda14))
    (hpb14 := (fun h => c4_contra hC4 hw_b1 (hp_b1).symm h (hw_b4).symm (Ne.symm (ne_of_adj_nadj (hc_pb1).symm (fun h2 => hn_w2 h2.symm))) hdb14))
    (hda14 := hda14)
    (hdb14 := hdb14)
    (hwa2 := hw_a2)
    (hwb2 := hw_b2)
    (hxa2 := (hno_a2 x1 hc_x1 hp_w1))
    (hxb2 := (hno_b2 x2 hc_x2 hp_w2))
    (hpw2 := (fun h => hno_a2 pa2 hc_pa2 h hp_a2))
    (hqw2 := (fun h => hno_b2 pb2 hc_pb2 h hp_b2))
    (hpa20 := (fun h => c4_contra hC4 hw_a2 (hp_a2).symm h (hw_a0).symm (Ne.symm (ne_of_adj_nadj (hc_pa2).symm (fun h2 => hn_w1 h2.symm))) (Ne.symm hda02)))
    (hpb20 := (fun h => c4_contra hC4 hw_b2 (hp_b2).symm h (hw_b0).symm (Ne.symm (ne_of_adj_nadj (hc_pb2).symm (fun h2 => hn_w2 h2.symm))) (Ne.symm hdb02)))
    (hpa21 := (fun h => c4_contra hC4 hw_a2 (hp_a2).symm h (hw_a1).symm (Ne.symm (ne_of_adj_nadj (hc_pa2).symm (fun h2 => hn_w1 h2.symm))) (Ne.symm hda12)))
    (hpb21 := (fun h => c4_contra hC4 hw_b2 (hp_b2).symm h (hw_b1).symm (Ne.symm (ne_of_adj_nadj (hc_pb2).symm (fun h2 => hn_w2 h2.symm))) (Ne.symm hdb12)))
    (hpa23 := (fun h => c4_contra hC4 hw_a2 (hp_a2).symm h (hw_a3).symm (Ne.symm (ne_of_adj_nadj (hc_pa2).symm (fun h2 => hn_w1 h2.symm))) hda23))
    (hpb23 := (fun h => c4_contra hC4 hw_b2 (hp_b2).symm h (hw_b3).symm (Ne.symm (ne_of_adj_nadj (hc_pb2).symm (fun h2 => hn_w2 h2.symm))) hdb23))
    (hda23 := hda23)
    (hdb23 := hdb23)
    (hpa24 := (fun h => c4_contra hC4 hw_a2 (hp_a2).symm h (hw_a4).symm (Ne.symm (ne_of_adj_nadj (hc_pa2).symm (fun h2 => hn_w1 h2.symm))) hda24))
    (hpb24 := (fun h => c4_contra hC4 hw_b2 (hp_b2).symm h (hw_b4).symm (Ne.symm (ne_of_adj_nadj (hc_pb2).symm (fun h2 => hn_w2 h2.symm))) hdb24))
    (hda24 := hda24)
    (hdb24 := hdb24)
    (hwa3 := hw_a3)
    (hwb3 := hw_b3)
    (hxa3 := (hno_a3 x1 hc_x1 hp_w1))
    (hxb3 := (hno_b3 x2 hc_x2 hp_w2))
    (hpw3 := (fun h => hno_a3 pa3 hc_pa3 h hp_a3))
    (hqw3 := (fun h => hno_b3 pb3 hc_pb3 h hp_b3))
    (hpa30 := (fun h => c4_contra hC4 hw_a3 (hp_a3).symm h (hw_a0).symm (Ne.symm (ne_of_adj_nadj (hc_pa3).symm (fun h2 => hn_w1 h2.symm))) (Ne.symm hda03)))
    (hpb30 := (fun h => c4_contra hC4 hw_b3 (hp_b3).symm h (hw_b0).symm (Ne.symm (ne_of_adj_nadj (hc_pb3).symm (fun h2 => hn_w2 h2.symm))) (Ne.symm hdb03)))
    (hpa31 := (fun h => c4_contra hC4 hw_a3 (hp_a3).symm h (hw_a1).symm (Ne.symm (ne_of_adj_nadj (hc_pa3).symm (fun h2 => hn_w1 h2.symm))) (Ne.symm hda13)))
    (hpb31 := (fun h => c4_contra hC4 hw_b3 (hp_b3).symm h (hw_b1).symm (Ne.symm (ne_of_adj_nadj (hc_pb3).symm (fun h2 => hn_w2 h2.symm))) (Ne.symm hdb13)))
    (hpa32 := (fun h => c4_contra hC4 hw_a3 (hp_a3).symm h (hw_a2).symm (Ne.symm (ne_of_adj_nadj (hc_pa3).symm (fun h2 => hn_w1 h2.symm))) (Ne.symm hda23)))
    (hpb32 := (fun h => c4_contra hC4 hw_b3 (hp_b3).symm h (hw_b2).symm (Ne.symm (ne_of_adj_nadj (hc_pb3).symm (fun h2 => hn_w2 h2.symm))) (Ne.symm hdb23)))
    (hpa34 := (fun h => c4_contra hC4 hw_a3 (hp_a3).symm h (hw_a4).symm (Ne.symm (ne_of_adj_nadj (hc_pa3).symm (fun h2 => hn_w1 h2.symm))) hda34))
    (hpb34 := (fun h => c4_contra hC4 hw_b3 (hp_b3).symm h (hw_b4).symm (Ne.symm (ne_of_adj_nadj (hc_pb3).symm (fun h2 => hn_w2 h2.symm))) hdb34))
    (hda34 := hda34)
    (hdb34 := hdb34)
    (hwa4 := hw_a4)
    (hwb4 := hw_b4)
    (hxa4 := (hno_a4 x1 hc_x1 hp_w1))
    (hxb4 := (hno_b4 x2 hc_x2 hp_w2))
    (hpw4 := (fun h => hno_a4 pa4 hc_pa4 h hp_a4))
    (hqw4 := (fun h => hno_b4 pb4 hc_pb4 h hp_b4))
    (hpa40 := (fun h => c4_contra hC4 hw_a4 (hp_a4).symm h (hw_a0).symm (Ne.symm (ne_of_adj_nadj (hc_pa4).symm (fun h2 => hn_w1 h2.symm))) (Ne.symm hda04)))
    (hpb40 := (fun h => c4_contra hC4 hw_b4 (hp_b4).symm h (hw_b0).symm (Ne.symm (ne_of_adj_nadj (hc_pb4).symm (fun h2 => hn_w2 h2.symm))) (Ne.symm hdb04)))
    (hpa41 := (fun h => c4_contra hC4 hw_a4 (hp_a4).symm h (hw_a1).symm (Ne.symm (ne_of_adj_nadj (hc_pa4).symm (fun h2 => hn_w1 h2.symm))) (Ne.symm hda14)))
    (hpb41 := (fun h => c4_contra hC4 hw_b4 (hp_b4).symm h (hw_b1).symm (Ne.symm (ne_of_adj_nadj (hc_pb4).symm (fun h2 => hn_w2 h2.symm))) (Ne.symm hdb14)))
    (hpa42 := (fun h => c4_contra hC4 hw_a4 (hp_a4).symm h (hw_a2).symm (Ne.symm (ne_of_adj_nadj (hc_pa4).symm (fun h2 => hn_w1 h2.symm))) (Ne.symm hda24)))
    (hpb42 := (fun h => c4_contra hC4 hw_b4 (hp_b4).symm h (hw_b2).symm (Ne.symm (ne_of_adj_nadj (hc_pb4).symm (fun h2 => hn_w2 h2.symm))) (Ne.symm hdb24)))
    (hpa43 := (fun h => c4_contra hC4 hw_a4 (hp_a4).symm h (hw_a3).symm (Ne.symm (ne_of_adj_nadj (hc_pa4).symm (fun h2 => hn_w1 h2.symm))) (Ne.symm hda34)))
    (hpb43 := (fun h => c4_contra hC4 hw_b4 (hp_b4).symm h (hw_b3).symm (Ne.symm (ne_of_adj_nadj (hc_pb4).symm (fun h2 => hn_w2 h2.symm))) (Ne.symm hdb34)))
    (hww := hww)
    (hdw := hdw)

/-- **Radius 2, no induced P9 ⇒ S ≤ 6n (session 6).** -/
theorem sum_le_six_mul_of_noP9 (hconn : G.Connected) (hC4 : ¬ HasC4 G) (c : α)
    (hc : ∀ v, G.dist c v ≤ 2) (hP : path G ≤ 8) :
    ∑ v, indepNeighborsCard G v ≤ 6 * Fintype.card α :=
  sum_le_six_mul_of_NH5 hconn hC4 c hc (NH5 hconn hC4 hP hc)

end NH5Sec

/-- **WOWII 133 for radius 2 whenever l(G) ≤ 7**, against the repo's own statement (session 6).
No induced P9: in the C4-free case NH(5) gives l ≤ 6 and the session-5 theorem applies; an induced
P9 gives 2 + l ≤ 9 ≤ path. -/
theorem conjecture133_of_radius_two_l_le_seven [Nontrivial α] (G : SimpleGraph α)
    [DecidableRel G.Adj] (h : G.Connected) (hr : G.radius.toNat = 2) (hl : l G ≤ 7) :
    let rad := G.radius.toNat
    let hasC4 := ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
    let cC4 : ℕ := if hasC4 then 0 else 1
    (rad : ℝ) + l G ^ cC4 ≤ (path G : ℝ) := by
  show Stmt G
  by_cases hP : path G ≤ 8
  · have hl6 : ¬ HasC4 G → l G ≤ 6 := by
      intro hC4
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
      haveI : Nonempty α := ⟨c⟩
      exact l_le_six_of_NH5 h hC4 c hdist (NH5 h hC4 hP hdist)
    by_cases hC4 : HasC4 G
    · exact stmt_of_C4free G h (fun h' => absurd hC4 h')
    · exact conjecture133_of_radius_two_l_le_six G h hr (hl6 hC4)
  · apply stmt_of_C4free G h
    intro _
    rw [hr]
    have : (9 : ℝ) ≤ path G := by exact_mod_cast (show 9 ≤ path G by omega)
    push_cast
    linarith

/-- **Everything known, one statement (session 6).** WOWII 133 holds for a connected graph G
whenever rad(G) = 1, or l(G) ≤ 3, or (rad(G) = 2 and l(G) ≤ 7), or l(G) ≤ rad(G) − 1. -/
theorem conjecture133_of_known_s6 [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected)
    (hs : G.radius.toNat = 1 ∨ l G ≤ 3 ∨ (G.radius.toNat = 2 ∧ l G ≤ 7) ∨
      l G ≤ (G.radius.toNat : ℝ) - 1) :
    let rad := G.radius.toNat
    let hasC4 := ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
    let cC4 : ℕ := if hasC4 then 0 else 1
    (rad : ℝ) + l G ^ cC4 ≤ (path G : ℝ) := by
  rcases hs with h1 | h2 | ⟨h3, h3'⟩ | h4
  · exact conjecture133_of_radius_one G h h1
  · exact conjecture133_of_l_le_three G h h2
  · exact conjecture133_of_radius_two_l_le_seven G h h3 h3'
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
#print axioms LeanHuntSmall.six_le_path_of_claw
#print axioms LeanHuntSmall.sum_le_two_mul_of_noP6
#print axioms LeanHuntSmall.conjecture133_of_radius_three_l_le_three
#print axioms LeanHuntSmall.conjecture133_of_l_le_three
#print axioms LeanHuntSmall.conjecture133_of_known'
#print axioms LeanHuntSmall.cross_three_core
#print axioms LeanHuntSmall.cross_deg_le_two
#print axioms LeanHuntSmall.typeI_forces
#print axioms LeanHuntSmall.typeII_childless
#print axioms LeanHuntSmall.two_triangles
#print axioms LeanHuntSmall.three_siblings
#print axioms LeanHuntSmall.D2_card_le
#print axioms LeanHuntSmall.sum_le_three_mul
#print axioms LeanHuntSmall.conjecture133_of_radius_two_l_le_four
#print axioms LeanHuntSmall.conjecture133_of_known''
#print axioms LeanHuntSmall.pair7
#print axioms LeanHuntSmall.sib7
#print axioms LeanHuntSmall.bar7
#print axioms LeanHuntSmall.nbr7
#print axioms LeanHuntSmall.sig7
#print axioms LeanHuntSmall.caseB_sum
#print axioms LeanHuntSmall.sib_D3
#print axioms LeanHuntSmall.caseA_sum
#print axioms LeanHuntSmall.sum_R2''
#print axioms LeanHuntSmall.sum_le_four_mul
#print axioms LeanHuntSmall.l_le_four_of_noP7
#print axioms LeanHuntSmall.conjecture133_of_radius_two_l_le_five
#print axioms LeanHuntSmall.conjecture133_of_known_s4
#print axioms LeanHuntSmall.clique_card_le_three
#print axioms LeanHuntSmall.sum_R2_of_NH
#print axioms LeanHuntSmall.sum_le_five_mul_of_NH
#print axioms LeanHuntSmall.l_le_five_of_NH
#print axioms LeanHuntSmall.conjecture133_of_radius_two_l_le_six_of_NH
#print axioms LeanHuntSmall.isInducedPath_eight
#print axioms LeanHuntSmall.nh4_local
#print axioms LeanHuntSmall.NH4
#print axioms LeanHuntSmall.sum_le_five_mul_of_noP8
#print axioms LeanHuntSmall.conjecture133_of_radius_two_l_le_six
#print axioms LeanHuntSmall.conjecture133_of_known_s5
#print axioms LeanHuntSmall.isInducedPath_nine
#print axioms LeanHuntSmall.nh5_local
#print axioms LeanHuntSmall.NH5
#print axioms LeanHuntSmall.sum_R2_of_NH5
#print axioms LeanHuntSmall.sum_le_six_mul_of_NH5
#print axioms LeanHuntSmall.l_le_six_of_NH5
#print axioms LeanHuntSmall.sum_le_six_mul_of_noP9
#print axioms LeanHuntSmall.conjecture133_of_radius_two_l_le_seven
#print axioms LeanHuntSmall.conjecture133_of_known_s6
