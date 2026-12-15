/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import MobiusPricingGames.FinitePopulation.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Topology.Algebra.Order.Field

/-! # Finite random matching

The draws are tuples of labels, each with the same probability. A draw of the focal
label contributes no rival. A tie rule specifies the conditional allocation share.
-/

namespace MobiusPricingGames.FinitePopulation

open Finset Filter Set
open scoped BigOperators Topology

/-- A tuple of independently and uniformly drawn labels, sampled with replacement. -/
abbrev Draws (N r : ℕ) := Fin r → Fin N

/-- The probability of allocation to the focal participant conditional on a draw.
The lowest action wins outright when there is no tie. -/
structure TieRule (N r : ℕ) where
  share : (Fin N → ℝ) → Fin N → ℝ → Draws N r → ℝ
  share_mem (p) (i) (z) (draws) : share p i z draws ∈ Icc (0 : ℝ) 1
  share_eq_one (p) (i) (z) (draws) :
    (∀ k, draws k = i ∨ z < p (draws k)) → share p i z draws = 1
  share_eq_zero (p) (i) (z) (draws) :
    (∃ k, draws k ≠ i ∧ p (draws k) < z) → share p i z draws = 0

namespace TieRule

variable {N r : ℕ} (T : TieRule N r)

/-- Ex ante allocation conditional on being the focal participant. -/
noncomputable def allocationProb (p : Fin N → ℝ) (i : Fin N) (z : ℝ) : ℝ :=
  (∑ draws : Draws N r, T.share p i z draws) / (N : ℝ) ^ r

/-- Interim payoff at a unilateral action. The outside option is zero. -/
noncomputable def payoff (anchor p : Fin N → ℝ) (i : Fin N) (z : ℝ) : ℝ :=
  surplus (T.allocationProb p i z) (anchor i) z

private def avoiding (s : Finset (Fin N)) : Finset (Draws N r) :=
  Fintype.piFinset (fun _ : Fin r ↦ sᶜ)

private theorem mem_avoiding (s : Finset (Fin N)) (draws : Draws N r) :
    draws ∈ avoiding s ↔ ∀ k, draws k ∉ s := by
  simp [avoiding, Fintype.mem_piFinset]

/-- Every draw avoids a given set of labels with probability determined by its cardinality. -/
theorem avoidance_probability (hN : 0 < N) (s : Finset (Fin N)) :
    ((@avoiding N r s).card : ℝ) / (N : ℝ) ^ r = sampleWeight N r s.card := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [avoiding, Fintype.card_piFinset_const, Finset.card_compl, Fintype.card_fin]
  unfold sampleWeight
  rw [Nat.cast_pow, Nat.cast_sub (by simpa using s.card_le_univ), ← div_pow]
  congr 1
  field_simp

private theorem sum_avoidance (s : Finset (Fin N)) :
    (∑ d : Draws N r, if d ∈ avoiding s then (1 : ℝ) else 0) = ((avoiding (r := r) s).card : ℝ) := by
  classical
  rw [← Finset.sum_filter]
  simp

/-- Strictly cheaper rival labels bound the allocation probability under any tie rule. -/
theorem allocationProb_le_avoidance (hN : 0 < N) {s : Finset (Fin N)}
    {p : Fin N → ℝ} {i : Fin N} {z : ℝ}
    (hlose : ∀ j ∈ s, j ≠ i ∧ p j < z) :
    T.allocationProb p i z ≤ sampleWeight N r s.card := by
  classical
  rw [← avoidance_probability (r := r) hN s, ← sum_avoidance (r := r)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro d _
  by_cases hd : d ∈ avoiding s
  · simpa [hd] using (T.share_mem p i z d).2
  · have hn := (mem_avoiding s d).not.mp hd
    push Not at hn
    obtain ⟨k, hk⟩ := hn
    simp [hd, T.share_eq_zero p i z d ⟨k, hlose (d k) hk⟩]

/-- When every surviving rival is strictly dearer, the avoidance bound is exact. -/
theorem allocationProb_eq_avoidance (hN : 0 < N) {s : Finset (Fin N)}
    {p : Fin N → ℝ} {i : Fin N} {z : ℝ}
    (hlose : ∀ j ∈ s, j ≠ i ∧ p j < z)
    (hwin : ∀ j ∉ s, j = i ∨ z < p j) :
    T.allocationProb p i z = sampleWeight N r s.card := by
  classical
  apply le_antisymm (T.allocationProb_le_avoidance hN hlose)
  rw [← avoidance_probability (r := r) hN s, ← sum_avoidance (r := r)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro d _
  by_cases hd : d ∈ avoiding s
  · have h := T.share_eq_one p i z d (fun k ↦ hwin (d k) ((mem_avoiding s d).mp hd k))
    simp [hd, h]
  · simpa [hd] using (T.share_mem p i z d).1

/-- At a strictly ordered profile, the current quote wins precisely when no cheaper label
is drawn. -/
theorem allocationProb_current (hN : 0 < N) {p : Fin N → ℝ} (hp : StrictMono p)
    (i : Fin N) : T.allocationProb p i (p i) = sampleWeight N r i := by
  rw [← Fin.card_Iio i]
  refine T.allocationProb_eq_avoidance hN (s := Finset.Iio i) ?_ ?_
  · simpa using fun j (hj : j < i) ↦ ⟨hj.ne, hp hj⟩
  · intro j hj
    have hij : i ≤ j := le_of_not_gt (fun h ↦ hj (Finset.mem_Iio.mpr h))
    rcases hij.eq_or_lt with h | h
    · exact Or.inl h.symm
    · exact Or.inr (hp h)

/-- Just past the next quote, the cheaper labels are those through the next rank, with the
focal label removed. -/
theorem allocationProb_above_next (hN : 0 < N) {p : Fin N → ℝ} (hp : StrictMono p)
    {i j : Fin N} (hij : j.val = i.val + 1) {z : ℝ} (hz : p j < z)
    (hz' : ∀ k, j < k → z < p k) :
    T.allocationProb p i z = sampleWeight N r (i.val + 1) := by
  have hij' : i ≤ j := show i.val ≤ j.val by omega
  have hc : ((Finset.Iic j).erase i).card = i.val + 1 := by
    rw [card_erase_of_mem (Finset.mem_Iic.mpr hij'), Fin.card_Iic]
    omega
  rw [← hc]
  refine T.allocationProb_eq_avoidance hN (s := (Finset.Iic j).erase i) ?_ ?_
  · intro k hk
    have hk' := mem_erase.mp hk
    exact ⟨hk'.1, (hp.monotone (Finset.mem_Iic.mp hk'.2)).trans_lt hz⟩
  · intro k hk
    by_cases hki : k = i
    · exact Or.inl hki
    · exact Or.inr (hz' k (lt_of_not_ge (fun hkj ↦ hk (mem_erase.mpr ⟨hki, mem_Iic.mpr hkj⟩))))

/-- The next-cutoff payoff compared by the revision rule is the right limit of its
unilateral payoff in the finite matching game. -/
theorem payoff_right_limit (hN : 0 < N) {p : Fin N → ℝ} (hp : StrictMono p)
    (anchor : Fin N → ℝ) {i j : Fin N} (hij : j.val = i.val + 1) :
    Tendsto (T.payoff anchor p i) (𝓝[Set.Ioi (p j)] p j)
      (𝓝 (surplus (sampleWeight N r (i.val + 1)) (anchor i) (p j))) := by
  have hz : ∀ᶠ z in 𝓝[Set.Ioi (p j)] p j, p j < z := self_mem_nhdsWithin
  have hhi (k : Fin N) : ∀ᶠ z in 𝓝[Set.Ioi (p j)] p j, j < k → z < p k := by
    by_cases hk : j < k
    · exact (eventually_lt_nhds (hp hk)).filter_mono nhdsWithin_le_nhds |>.mono (fun _ h _ ↦ h)
    · exact Filter.Eventually.of_forall (fun _ h ↦ (hk h).elim)
  have he : T.payoff anchor p i =ᶠ[𝓝[Set.Ioi (p j)] p j]
      (fun z ↦ surplus (sampleWeight N r (i.val + 1)) (anchor i) z) := by
    filter_upwards [hz, Filter.eventually_all.mpr hhi] with z h1 h2
    rw [payoff, T.allocationProb_above_next hN hp hij h1 h2]
  apply Filter.Tendsto.congr' he.symm
  have hc : Continuous (fun z : ℝ ↦ surplus (sampleWeight N r (i.val + 1)) (anchor i) z) := by
    unfold surplus
    fun_prop
  exact hc.continuousWithinAt

private theorem pow_sub_pow_le_mul_sub {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a)
    (ha : a ≤ 1) (r : ℕ) : a ^ r - b ^ r ≤ (r : ℝ) * (a - b) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hb1 : b ≤ 1 := hba.trans ha
    calc
      _ = a ^ r * (a - b) + b * (a ^ r - b ^ r) := by rw [pow_succ, pow_succ]; ring
      _ ≤ 1 * (a - b) + b * ((r : ℝ) * (a - b)) :=
        add_le_add (mul_le_mul_of_nonneg_right (pow_le_one₀ (hb.trans hba) ha) (sub_nonneg.mpr hba))
          (mul_le_mul_of_nonneg_left ih hb)
      _ ≤ 1 * (a - b) + 1 * ((r : ℝ) * (a - b)) :=
        add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hb1
          (mul_nonneg (Nat.cast_nonneg r) (sub_nonneg.mpr hba)))
      _ = _ := by push_cast; ring

/-- Removing one forbidden label increases survival probability by at most r/N. -/
theorem sampleWeight_gap_le (hN : 0 < N) {j : ℕ} (hj : j < N) :
    sampleWeight N r j - sampleWeight N r (j + 1) ≤ (r : ℝ) / N := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hb : 0 ≤ 1 - ((j + 1 : ℕ) : ℝ) / N := by
    apply sub_nonneg.mpr
    rw [div_le_iff₀ hn, one_mul]
    exact_mod_cast hj
  have hba : 1 - ((j + 1 : ℕ) : ℝ) / N ≤ 1 - (j : ℝ) / N :=
    sub_le_sub_left (div_le_div_of_nonneg_right (by exact_mod_cast j.le_succ) hn.le) _
  unfold sampleWeight
  calc
    _ ≤ (r : ℝ) * ((1 - (j : ℝ) / N) - (1 - ((j + 1 : ℕ) : ℝ) / N)) :=
      pow_sub_pow_le_mul_sub hb hba (sub_le_self _ (by positivity)) r
    _ = _ := by push_cast; ring

/-- At the first rank whose quote weakly exceeds the deviation, removing the focal
label accounts for at most r/N additional probability. -/
theorem allocationProb_le_first_rank (hN : 0 < N) {p : Fin N → ℝ} (i j : Fin N)
    {z : ℝ} (hbefore : ∀ k, k < j → p k < z) :
    T.allocationProb p i z ≤ sampleWeight N r j + (r : ℝ) / N := by
  let s := (Finset.Iio j).erase i
  have hu := T.allocationProb_le_avoidance hN (s := s) (i := i) (z := z) (p := p) (by
    intro k hk
    have e := mem_erase.mp hk
    exact ⟨e.1, hbefore k (Finset.mem_Iio.mp e.2)⟩)
  by_cases hij : i < j
  · have hc : s.card = j.val - 1 := by
      simp only [s, card_erase_of_mem (Finset.mem_Iio.mpr hij), Fin.card_Iio]
    rw [hc] at hu
    have hgap := sampleWeight_gap_le (r := r) hN (j := j.val - 1) (by
      have := j.isLt
      omega)
    rw [show j.val - 1 + 1 = j.val by
      have : i.val < j.val := hij
      omega] at hgap
    linarith
  · have hc : s.card = j.val := by
      dsimp [s]
      rw [erase_eq_of_notMem (fun hj ↦ hij (Finset.mem_Iio.mp hj)), Fin.card_Iio]
    rw [hc] at hu
    exact hu.trans (le_add_of_nonneg_right (by positivity))

/-- Above all the quotes, allocation requires every draw to be the focal label. -/
theorem allocationProb_above_all (hN : 0 < N) {p : Fin N → ℝ} (i : Fin N)
    {z : ℝ} (hz : ∀ k, p k < z) :
    T.allocationProb p i z = ((1 : ℝ) / N) ^ r := by
  have h := T.allocationProb_eq_avoidance hN (s := univ.erase i) (p := p) (i := i) (z := z)
    (fun j hj ↦ ⟨(mem_erase.mp hj).1, hz j⟩) (by
      intro j hj
      left
      by_contra hn
      exact hj (mem_erase.mpr ⟨hn, mem_univ _⟩))
  rw [h, card_erase_of_mem (mem_univ i), Finset.card_univ, Fintype.card_fin]
  unfold sampleWeight
  congr 1
  rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  field_simp
  ring

end TieRule

end MobiusPricingGames.FinitePopulation
