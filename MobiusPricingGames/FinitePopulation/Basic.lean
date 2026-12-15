/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Scalar price revision against an empirical step distribution

Each coordinate belongs to a permanent firm. A firm compares the profit at its current quote
with the right limit of profit at the next quote. The last firm compares with its outside option.
The update is a convex combination of the current quote, the next quote, and the firm's own
break-even price. Decreasing survival losses preserve the order of the quotes.
-/

namespace MobiusPricingGames.FinitePopulation

open scoped BigOperators

/-- Survival probabilities by number of strictly cheaper rivals and the break-even price
of each firm. The extra cutoff at `N` represents exit. -/
structure Market (N : ℕ) where
  weight : ℕ → ℝ
  anchor : Fin N → ℝ
  weight_nonneg : ∀ i ≤ N, 0 ≤ weight i
  weight_le_one : ∀ i : Fin N, weight i ≤ 1
  exit_weight : weight N = 0
  gap_pos : ∀ i : Fin N, 0 < weight i - weight (i.val + 1)
  gap_decreasing : ∀ i, i + 1 < N →
    weight (i + 1) - weight (i + 2) ≤ weight i - weight (i + 1)
  anchor_mono : Monotone anchor

variable {N : ℕ}

/-- Profit over the best outside option, which is taken if the firm loses.
Here `anchor` includes both production cost and the forgone outside payoff. -/
noncomputable def surplus (weight anchor price : ℝ) : ℝ := weight * (price - anchor)

/-- Taking the optimal outside action turns expected utility into the outside payoff
plus a markup over effective cost weighted by the chance of winning. -/
theorem optimized_exit {Action : Type*} (payoff : Action → ℝ) (best : Action)
    (hbest : ∀ action, payoff action ≤ payoff best) (w cost price : ℝ) (hw : w ≤ 1) :
    (∀ action, w * (price - cost) + (1 - w) * payoff action ≤
      payoff best + surplus w (cost + payoff best) price) ∧
    w * (price - cost) + (1 - w) * payoff best =
      payoff best + surplus w (cost + payoff best) price := by
  have heq : w * (price - cost) + (1 - w) * payoff best =
      payoff best + surplus w (cost + payoff best) price := by
    unfold surplus
    ring
  refine ⟨fun action ↦ ?_, heq⟩
  rw [← heq]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (hbest action) (sub_nonneg.mpr hw)) _

/-- The survival mass lost on passing a single quote. -/
noncomputable def gap (m : Market N) (i : ℕ) : ℝ := m.weight i - m.weight (i + 1)

private theorem weight_pos (m : Market N) (i : Fin N) : 0 < m.weight i := by
  linarith [m.gap_pos i, m.weight_nonneg (i.val + 1) i.isLt]

/-- The next firm's quote, with a dummy value that is multiplied by zero at exit. -/
def nextQuote (p : Fin N → ℝ) (i : Fin N) : ℝ :=
  if h : i.val + 1 < N then p ⟨i.val + 1, h⟩ else 0

private theorem next_index_eq_exit {i : Fin N} (h : ¬ i.val + 1 < N) : i.val + 1 = N := by
  have := i.isLt
  omega

/-- Revise the quote using the difference between the two unilateral payoffs. -/
noncomputable def revise (m : Market N) (h : ℝ) (p : Fin N → ℝ) (i : Fin N) : ℝ :=
  p i + h * (surplus (m.weight (i.val + 1)) (m.anchor i) (nextQuote p i) -
    surplus (m.weight i) (m.anchor i) (p i))

/-- The payoffs at the two cutoffs give an affine update with nonnegative weights
for step sizes in `[0, 1]`. -/
theorem revise_eq (m : Market N) (h : ℝ) (p : Fin N → ℝ) (i : Fin N) :
    revise m h p i = (1 - h * m.weight i) * p i +
      h * m.weight (i.val + 1) * nextQuote p i + h * gap m i * m.anchor i := by
  unfold revise surplus gap
  ring

/-- Quotes lie between break-even and the cap and are ordered by firm index. -/
def Feasible (m : Market N) (cap : ℝ) (p : Fin N → ℝ) : Prop :=
  (∀ i, m.anchor i ≤ p i ∧ p i ≤ cap) ∧
    ∀ (i : Fin N) (hi : i.val + 1 < N), p i ≤ p ⟨i.val + 1, hi⟩

private theorem revise_self_weight_nonneg (m : Market N) (i : Fin N) {h : ℝ}
    (hh₀ : 0 ≤ h) (hh₁ : h ≤ 1) : 0 ≤ 1 - h * m.weight i := by
  have hw := m.weight_le_one i
  nlinarith [mul_le_mul_of_nonneg_left hw hh₀]

private theorem revise_sub_eq (m : Market N) (h : ℝ) (p : Fin N → ℝ) (i : Fin N)
    (hi : i.val + 1 < N) :
    revise m h p ⟨i.val + 1, hi⟩ - revise m h p i =
      (1 - h * m.weight i) * (p ⟨i.val + 1, hi⟩ - p i) +
      h * m.weight (i.val + 2) * (nextQuote p ⟨i.val + 1, hi⟩ - p ⟨i.val + 1, hi⟩) +
      h * (gap m i - gap m (i.val + 1)) * (p ⟨i.val + 1, hi⟩ - m.anchor ⟨i.val + 1, hi⟩) +
      h * gap m i * (m.anchor ⟨i.val + 1, hi⟩ - m.anchor i) := by
  have hnext : nextQuote p i = p ⟨i.val + 1, hi⟩ := by simp [nextQuote, hi]
  rw [revise_eq, revise_eq, hnext]
  unfold gap
  ring

private theorem revise_order_margin (m : Market N) {h cap : ℝ} {p : Fin N → ℝ}
    (hh₀ : 0 ≤ h) (hh₁ : h ≤ 1) (hp : Feasible m cap p)
    (i : Fin N) (hi : i.val + 1 < N) :
    h * gap m i * (m.anchor ⟨i.val + 1, hi⟩ - m.anchor i) ≤
      revise m h p ⟨i.val + 1, hi⟩ - revise m h p i := by
  rw [revise_sub_eq]
  have hself := mul_nonneg (revise_self_weight_nonneg m i hh₀ hh₁) (sub_nonneg.mpr (hp.2 i hi))
  have hgap : 0 ≤ h * (gap m i - gap m (i.val + 1)) *
      (p ⟨i.val + 1, hi⟩ - m.anchor ⟨i.val + 1, hi⟩) :=
    mul_nonneg (mul_nonneg hh₀ (sub_nonneg.mpr (m.gap_decreasing i hi)))
      (sub_nonneg.mpr (hp.1 ⟨i.val + 1, hi⟩).1)
  have hnext : 0 ≤ h * m.weight (i.val + 2) *
      (nextQuote p ⟨i.val + 1, hi⟩ - p ⟨i.val + 1, hi⟩) := by
    by_cases hj : i.val + 2 < N
    · rw [nextQuote, dite_eq_left hj]
      exact mul_nonneg (mul_nonneg hh₀ (m.weight_nonneg _ (by omega)))
        (sub_nonneg.mpr (hp.2 ⟨i.val + 1, hi⟩ hj))
    · have he : i.val + 2 = N := by omega
      simp [he, m.exit_weight]
  linarith

/-- Updates preserve the bounds and the ordering, even at zero quote gaps. -/
theorem revise_feasible (m : Market N) {h cap : ℝ} {p : Fin N → ℝ}
    (hh₀ : 0 ≤ h) (hh₁ : h ≤ 1) (hp : Feasible m cap p) :
    Feasible m cap (revise m h p) := by
  constructor
  · intro i
    rw [revise_eq]
    have hself := revise_self_weight_nonneg m i hh₀ hh₁
    have hnext := mul_nonneg hh₀ (m.weight_nonneg (i.val + 1) i.isLt)
    have hgap : 0 ≤ h * gap m i := mul_nonneg hh₀ (m.gap_pos i).le
    have hsum : (1 - h * m.weight i) + h * m.weight (i.val + 1) + h * gap m i = 1 := by
      unfold gap
      ring
    by_cases hi : i.val + 1 < N
    · rw [nextQuote, dite_eq_left hi]
      have hmono : m.anchor i ≤ m.anchor ⟨i.val + 1, hi⟩ := m.anchor_mono (by
        change i.val ≤ i.val + 1
        omega)
      have hlow := hmono.trans (hp.1 ⟨i.val + 1, hi⟩).1
      have hhigh := (hp.1 ⟨i.val + 1, hi⟩).2
      constructor
      · linear_combination
          mul_le_mul_of_nonneg_left (hp.1 i).1 hself +
          mul_le_mul_of_nonneg_left hlow hnext - m.anchor i * hsum
      · linear_combination
          mul_le_mul_of_nonneg_left (hp.1 i).2 hself +
          mul_le_mul_of_nonneg_left hhigh hnext +
          mul_le_mul_of_nonneg_left ((hp.1 i).1.trans (hp.1 i).2) hgap + cap * hsum
    · rw [next_index_eq_exit hi, m.exit_weight]
      have hsum' : (1 - h * m.weight i) + h * gap m i = 1 := by
        simpa [next_index_eq_exit hi, m.exit_weight] using hsum
      constructor
      · linear_combination mul_le_mul_of_nonneg_left (hp.1 i).1 hself - m.anchor i * hsum'
      · linear_combination mul_le_mul_of_nonneg_left (hp.1 i).2 hself +
          mul_le_mul_of_nonneg_left ((hp.1 i).1.trans (hp.1 i).2) hgap + cap * hsum'
  · intro i hi
    have hmono : m.anchor i ≤ m.anchor ⟨i.val + 1, hi⟩ := m.anchor_mono (by
      change i.val ≤ i.val + 1
      omega)
    exact sub_nonneg.mp ((mul_nonneg (mul_nonneg hh₀ (m.gap_pos i).le)
      (sub_nonneg.mpr hmono)).trans (revise_order_margin m hh₀ hh₁ hp i hi))

/-- Strictly ordered break-even prices give strictly ordered revised quotes. -/
theorem revise_strict (m : Market N) {h cap : ℝ} {p : Fin N → ℝ}
    (hh₀ : 0 < h) (hh₁ : h ≤ 1) (hp : Feasible m cap p) (ha : StrictMono m.anchor)
    (i : Fin N) (hi : i.val + 1 < N) : revise m h p i < revise m h p ⟨i.val + 1, hi⟩ := by
  have hmono : m.anchor i < m.anchor ⟨i.val + 1, hi⟩ := ha (by
    change i.val < i.val + 1
    omega)
  exact sub_pos.mp (lt_of_lt_of_le (mul_pos (mul_pos hh₀ (m.gap_pos i)) (sub_pos.mpr hmono))
    (revise_order_margin m hh₀.le hh₁ hp i hi))

/-- The numerator of a tail average, accumulated backwards from the exit cutoff. -/
noncomputable def tail (m : Market N) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
    if h : k < N then gap m (N - 1 - k) * m.anchor ⟨N - 1 - k, by omega⟩ + tail m k
    else tail m k

/-- The stationary quote is the survival-loss-weighted mean of the remaining anchors. -/
noncomputable def rest (m : Market N) (i : Fin N) : ℝ := tail m (N - i.val) / m.weight i

private theorem tail_succ (m : Market N) (i : Fin N) :
    tail m (N - i.val) = gap m i * m.anchor i + tail m (N - (i.val + 1)) := by
  have hi := i.isLt
  have hcount : N - i.val = (N - (i.val + 1)) + 1 := by omega
  rw [hcount, tail, dite_eq_left (by omega : N - (i.val + 1) < N)]
  have hj : N - 1 - (N - (i.val + 1)) = i.val := by omega
  simp [hj]

private theorem weight_mul_rest (m : Market N) (i : Fin N) :
    m.weight i * rest m i = tail m (N - i.val) := by
  rw [rest, mul_div_cancel₀ _ (weight_pos m i).ne']

/-- At the stationary profile a firm is indifferent between the two comparison payoffs. -/
theorem rest_balance (m : Market N) (i : Fin N) :
    m.weight i * rest m i = gap m i * m.anchor i +
      m.weight (i.val + 1) * nextQuote (rest m) i := by
  rw [weight_mul_rest, tail_succ]
  by_cases hi : i.val + 1 < N
  · rw [nextQuote, dite_eq_left hi]
    exact congrArg (gap m i * m.anchor i + ·) (weight_mul_rest m ⟨i.val + 1, hi⟩).symm
  · simp [next_index_eq_exit hi, m.exit_weight, tail]

/-- Every step size fixes the weighted-tail profile. -/
theorem revise_rest (m : Market N) (h : ℝ) : revise m h (rest m) = rest m := by
  funext i
  rw [revise_eq]
  linear_combination -h * rest_balance m i

private theorem nextQuote_sub_le {p q : Fin N → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hpq : ∀ i, |p i - q i| ≤ D) (i : Fin N) : |nextQuote p i - nextQuote q i| ≤ D := by
  unfold nextQuote
  split <;> simp_all

/-- Synchronous revisions contract the maximum quote error by `1 - h * δ` whenever
each survival loss is at least `δ`. -/
theorem revise_contracts (m : Market N) {h δ D : ℝ} {p q : Fin N → ℝ}
    (hh₀ : 0 ≤ h) (hh₁ : h ≤ 1) (hD : 0 ≤ D) (hδ : ∀ i : Fin N, δ ≤ gap m i)
    (hpq : ∀ i, |p i - q i| ≤ D) (i : Fin N) :
    |revise m h p i - revise m h q i| ≤ (1 - h * δ) * D := by
  have hs := revise_self_weight_nonneg m i hh₀ hh₁
  have hn := mul_nonneg hh₀ (m.weight_nonneg (i.val + 1) i.isLt)
  rw [revise_eq, revise_eq]
  have hsplit : (1 - h * m.weight i) * p i + h * m.weight (i.val + 1) * nextQuote p i +
      h * gap m i * m.anchor i - ((1 - h * m.weight i) * q i +
      h * m.weight (i.val + 1) * nextQuote q i + h * gap m i * m.anchor i) =
    (1 - h * m.weight i) * (p i - q i) +
      (h * m.weight (i.val + 1)) * (nextQuote p i - nextQuote q i) := by ring
  rw [hsplit]
  calc
    _ ≤ |(1 - h * m.weight i) * (p i - q i)| +
        |(h * m.weight (i.val + 1)) * (nextQuote p i - nextQuote q i)| := abs_add_le _ _
    _ ≤ (1 - h * gap m i) * D := by
      rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg hn]
      unfold gap
      linear_combination mul_le_mul_of_nonneg_left (hpq i) hs +
        mul_le_mul_of_nonneg_left (nextQuote_sub_le hD hpq i) hn
    _ ≤ _ := mul_le_mul_of_nonneg_right (by gcongr; exact hδ i) hD

/-- The vector of actual firm quotes after `k` synchronous revisions. -/
noncomputable def quotes (m : Market N) (h : ℝ) (p : Fin N → ℝ) : ℕ → Fin N → ℝ
  | 0 => p
  | k + 1 => revise m h (quotes m h p k)

/-- Every iterate remains feasible. -/
theorem quotes_feasible (m : Market N) {h cap : ℝ} {p : Fin N → ℝ}
    (hh₀ : 0 ≤ h) (hh₁ : h ≤ 1) (hp : Feasible m cap p) (k : ℕ) :
    Feasible m cap (quotes m h p k) := by
  induction k with
  | zero => exact hp
  | succ k ih => exact revise_feasible m hh₀ hh₁ ih

/-- A geometric error bound applies to each firm's last iterate. -/
theorem quotes_error (m : Market N) {h δ D : ℝ} {p : Fin N → ℝ}
    (hh₀ : 0 ≤ h) (hh₁ : h ≤ 1) (hq : 0 ≤ 1 - h * δ) (hD : 0 ≤ D)
    (hδ : ∀ i : Fin N, δ ≤ gap m i) (hp : ∀ i, |p i - rest m i| ≤ D)
    (k : ℕ) (i : Fin N) : |quotes m h p k i - rest m i| ≤ (1 - h * δ) ^ k * D := by
  induction k generalizing i with
  | zero => simpa [quotes] using hp i
  | succ k ih =>
    calc
      _ = |revise m h (quotes m h p k) i - revise m h (rest m) i| := by rw [revise_rest, quotes]
      _ ≤ (1 - h * δ) * ((1 - h * δ) ^ k * D) :=
        revise_contracts m hh₀ hh₁ (mul_nonneg (pow_nonneg hq _) hD) hδ ih i
      _ = _ := by rw [pow_succ', mul_assoc]

/-- **Last-iterate convergence.** For a nonempty population and positive step size at
most one, every quote is within any prescribed tolerance once enough rounds have elapsed. -/
theorem quotes_converge (m : Market N) (hN : 0 < N) {h : ℝ}
    (hh₀ : 0 < h) (hh₁ : h ≤ 1) (p : Fin N → ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ i, |quotes m h p k i - rest m i| < ε := by
  classical
  have hpop : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ (fun i : Fin N ↦ gap m i)
    hpop
  have hδ (i : Fin N) : gap m j ≤ gap m i := hj i (Finset.mem_univ i)
  have hδ₁ : gap m j ≤ 1 := by
    unfold gap
    have := m.weight_nonneg (j.val + 1) j.isLt
    linarith [m.weight_le_one j]
  have hq₀ : 0 ≤ 1 - h * gap m j := by
    nlinarith [mul_le_mul_of_nonneg_left hδ₁ hh₀.le]
  have hq₁ : 1 - h * gap m j < 1 := sub_lt_self _ (mul_pos hh₀ (m.gap_pos j))
  obtain ⟨l, _, hl⟩ := Finset.exists_max_image Finset.univ (fun i ↦ |p i - rest m i|) hpop
  let D := |p l - rest m l| + 1
  have hD : 0 < D := by dsimp [D]; positivity
  have hp (i : Fin N) : |p i - rest m i| ≤ D := by
    exact (hl i (Finset.mem_univ i)).trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (div_pos hε hD) hq₁
  refine ⟨K, fun k hk i ↦ ?_⟩
  calc
    _ ≤ (1 - h * gap m j) ^ k * D := quotes_error m hh₀.le hh₁ hq₀ hD.le hδ hp k i
    _ ≤ (1 - h * gap m j) ^ K * D :=
      mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq₀ hq₁.le hk) hD.le
    _ < ε := (lt_div_iff₀ hD).mp hK

/-- The limiting quotes are feasible whenever the cap covers every break-even price. -/
theorem rest_feasible (m : Market N) (hN : 0 < N) {cap : ℝ}
    (hc : ∀ i, m.anchor i ≤ cap) : Feasible m cap (rest m) := by
  have hstart : Feasible m cap m.anchor :=
    ⟨fun i ↦ ⟨le_rfl, hc i⟩,
      fun i hi ↦ m.anchor_mono
        (show i ≤ (⟨i.val + 1, hi⟩ : Fin N) from Nat.le_succ i.val)⟩
  have hpath (k : ℕ) := quotes_feasible m zero_le_one le_rfl hstart k
  have ht := quotes_converge m hN zero_lt_one le_rfl m.anchor
  constructor
  · intro i
    constructor
    · by_contra! hi
      obtain ⟨K, hK⟩ := ht (m.anchor i - rest m i) (sub_pos.mpr hi)
      linarith [(abs_lt.mp (hK K le_rfl i)).2, ((hpath K).1 i).1]
    · by_contra! hi
      obtain ⟨K, hK⟩ := ht (rest m i - cap) (sub_pos.mpr hi)
      linarith [(abs_lt.mp (hK K le_rfl i)).1, ((hpath K).1 i).2]
  · intro i hi
    let j : Fin N := ⟨i.val + 1, hi⟩
    change rest m i ≤ rest m j
    by_contra! hij
    obtain ⟨K, hK⟩ := ht ((rest m i - rest m j) / 2) (by linarith)
    linarith [(abs_lt.mp (hK K le_rfl i)).1, (abs_lt.mp (hK K le_rfl j)).2,
      show quotes m 1 m.anchor K i ≤ quotes m 1 m.anchor K j from (hpath K).2 i hi]

/-- The weighted-tail profile is the only fixed point of a positive revision step. -/
theorem fixed_iff_rest (m : Market N) (hN : 0 < N) {h : ℝ}
    (hh₀ : 0 < h) (hh₁ : h ≤ 1) (p : Fin N → ℝ) : revise m h p = p ↔ p = rest m := by
  constructor
  · intro hp
    have hpath (k : ℕ) : quotes m h p k = p := by
      induction k with
      | zero => rfl
      | succ k ih => rw [quotes, ih, hp]
    funext i
    by_contra hne
    obtain ⟨K, hK⟩ := quotes_converge m hN hh₀ hh₁ p _ (abs_pos.mpr (sub_ne_zero.mpr hne))
    exact lt_irrefl _ (by simpa only [hpath] using hK K le_rfl i)
  · rintro rfl
    exact revise_rest m h

private theorem rest_mimic_difference (m : Market N) (i j : Fin N) (hj : j.val + 1 < N) :
    surplus (m.weight (j.val + 1)) (m.anchor i) (rest m ⟨j.val + 1, hj⟩) -
      surplus (m.weight j) (m.anchor i) (rest m j) = gap m j * (m.anchor i - m.anchor j) := by
  have hb := rest_balance m j
  rw [nextQuote, dite_eq_left hj] at hb
  unfold surplus gap at *
  linear_combination -hb

private theorem rel_of_adjacent {r : ℝ → ℝ → Prop} [IsTrans ℝ r] [Std.Refl r]
    {f : ℕ → ℝ} {a b : ℕ} (hab : a ≤ b) (h : ∀ k, a ≤ k → k < b → r (f k) (f (k + 1))) :
    r (f a) (f b) := by
  induction hab with
  | refl => exact refl _
  | @step b hab ih =>
    exact _root_.trans
      (ih (fun k hak hkb ↦ h k hak (Nat.lt_succ_of_lt hkb))) (h b hab (by omega))

/-- **Discrete envelope inequality.** At the limit, the payoff evaluated at the
other cutoff's quote and survival weight is maximized at the firm's own cutoff. -/
theorem rest_mimic_best (m : Market N) (i j : Fin N) :
    surplus (m.weight j) (m.anchor i) (rest m j) ≤
      surplus (m.weight i) (m.anchor i) (rest m i) := by
  let value (k : ℕ) :=
    if hk : k < N then surplus (m.weight k) (m.anchor i) (rest m ⟨k, hk⟩) else 0
  have hchange (k : ℕ) (hk : k + 1 < N) : value (k + 1) - value k =
      gap m k * (m.anchor i - m.anchor ⟨k, by omega⟩) := by
    simpa [value, hk, show k < N by omega] using rest_mimic_difference m i ⟨k, by omega⟩ hk
  suffices value j ≤ value i by simpa [value, i.isLt, j.isLt] using this
  rcases le_total j.val i.val with hji | hij
  · refine rel_of_adjacent (r := (· ≤ ·)) (f := value) hji ?_
    intro k _ hki
    have hk : k + 1 < N := by have := i.isLt; omega
    have ham : m.anchor ⟨k, by omega⟩ ≤ m.anchor i := m.anchor_mono (by
      change k ≤ i.val
      omega)
    apply sub_nonneg.mp
    rw [hchange k hk]
    exact mul_nonneg (m.gap_pos ⟨k, by omega⟩).le (sub_nonneg.mpr ham)
  · refine rel_of_adjacent (r := (· ≥ ·)) (f := value) hij ?_
    intro k hik hkj
    have hk : k + 1 < N := by have := j.isLt; omega
    have ham : m.anchor i ≤ m.anchor ⟨k, by omega⟩ := m.anchor_mono (by
      change i.val ≤ k
      exact hik)
    apply sub_nonpos.mp
    rw [hchange k hk]
    exact mul_nonpos_of_nonneg_of_nonpos (m.gap_pos ⟨k, by omega⟩).le (sub_nonpos.mpr ham)

/-- Any deviation in a price step can gain at most the extra survival mass times
the available markup. The extra mass accounts for removing the deviating firm. -/
theorem deviation_bound (m : Market N) (i j : Fin N) {price w γ R : ℝ}
    (hγ : 0 ≤ γ) (hwj : w ≤ m.weight j + γ)
    (hprice : price ≤ rest m j) (hmarkup : 0 ≤ price - m.anchor i)
    (hR : price - m.anchor i ≤ R) :
    surplus w (m.anchor i) price ≤ surplus (m.weight i) (m.anchor i) (rest m i) + γ * R := by
  calc
    _ ≤ surplus (m.weight j + γ) (m.anchor i) price :=
      mul_le_mul_of_nonneg_right hwj hmarkup
    _ = surplus (m.weight j) (m.anchor i) price + γ * (price - m.anchor i) := by
      unfold surplus
      ring
    _ ≤ surplus (m.weight j) (m.anchor i) (rest m j) + γ * R :=
      add_le_add (mul_le_mul_of_nonneg_left (sub_le_sub_right hprice _)
        (m.weight_nonneg _ j.isLt.le))
        (mul_le_mul_of_nonneg_left hR hγ)
    _ ≤ _ := add_le_add_left (rest_mimic_best m i j) _

/-- The probability that each of `r` independent draws avoids the `i` cheaper slots,
when the focal firm's slot is empty. The extra cutoff `i = N` is exit. -/
noncomputable def sampleWeight (N r i : ℕ) : ℝ := (1 - (i : ℝ) / N) ^ r

private theorem sampleBase_nonneg {N i : ℕ} (hN : 0 < N) (hi : i ≤ N) :
    0 ≤ 1 - (i : ℝ) / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  apply sub_nonneg.mpr
  rw [div_le_iff₀ hN', one_mul]
  exact_mod_cast hi

private theorem pow_adjacent_gap {a b c : ℝ} (hc : 0 ≤ c) (hcb : c ≤ b)
    (hstep : a - b = b - c) (r : ℕ) : b ^ r - c ^ r ≤ a ^ r - b ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hba : b ≤ a := by linarith
    have hpow : c ^ r ≤ b ^ r := pow_le_pow_left₀ hc hcb r
    have hfirst := mul_le_mul hba ih (sub_nonneg.mpr hpow) ((hc.trans hcb).trans hba)
    have hsecond := mul_le_mul_of_nonneg_left hpow (sub_nonneg.mpr hcb)
    rw [pow_succ', pow_succ', pow_succ']
    linear_combination hfirst + hsecond - b ^ r * hstep

/-- Independent uniform slot matching satisfies the hypotheses for every positive number
of rival draws and every finite ordered vector of break-even prices. -/
noncomputable def sampledMarket {N r : ℕ} (hN : 0 < N) (hr : 0 < r)
    (anchor : Fin N → ℝ) (ha : Monotone anchor) : Market N where
  weight := sampleWeight N r
  anchor := anchor
  anchor_mono := ha
  weight_nonneg i hi := pow_nonneg (sampleBase_nonneg hN hi) _
  weight_le_one i := by
    unfold sampleWeight
    exact pow_le_one₀ (sampleBase_nonneg hN i.isLt.le) (sub_le_self _ (by positivity))
  exit_weight := by
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    simp [sampleWeight, hN', hr.ne']
  gap_pos i := by
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have hi : (i.val : ℝ) < ((i.val + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self _
    apply sub_pos.mpr
    exact pow_lt_pow_left₀ (sub_lt_sub_left ((div_lt_div_iff_of_pos_right hN').mpr hi) 1)
      (sampleBase_nonneg hN i.isLt) hr.ne'
  gap_decreasing i hi := by
    unfold sampleWeight
    refine pow_adjacent_gap (sampleBase_nonneg hN (show i + 2 ≤ N by omega)) ?_ ?_ r
    · have hN' : (0 : ℝ) ≤ N := by positivity
      exact sub_le_sub_left (div_le_div_of_nonneg_right (by exact_mod_cast (show i + 1 ≤ i + 2 by
        omega)) hN') _
    · push_cast
      ring

/-- The smallest survival loss is the probability that every sampled slot is empty. -/
theorem sampled_gap_lower {N r : ℕ} (hN : 0 < N) (hr : 0 < r)
    {anchor : Fin N → ℝ} (ha : Monotone anchor) (i : Fin N) :
    ((1 : ℝ) / N) ^ r ≤ gap (sampledMarket hN hr anchor ha) i := by
  let m := sampledMarket hN hr anchor ha
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hlast : gap m (N - 1) = ((1 : ℝ) / N) ^ r := by
    unfold gap
    rw [show N - 1 + 1 = N by omega, m.exit_weight, sub_zero]
    change (1 - ((N - 1 : ℕ) : ℝ) / (N : ℝ)) ^ r = _
    congr 1
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    field_simp
    ring
  rw [← hlast]
  exact rel_of_adjacent (r := (· ≥ ·)) (f := gap m) (by have := i.isLt; omega)
    (fun k _ hk ↦ m.gap_decreasing k (by omega))

/-- The anchor indexed by a natural number, with a dummy value beyond the final rank. -/
def Market.anchorAt (m : Market N) (j : ℕ) : ℝ :=
  if hj : j < N then m.anchor ⟨j, hj⟩ else 0

private theorem tail_eq_sum (m : Market N) (k : ℕ) (hk : k ≤ N) :
    tail m k = ∑ j ∈ Finset.Ico (N - k) N, gap m j * m.anchorAt j := by
  induction k with
  | zero => simp [tail]
  | succ k ih =>
    have hk' : k < N := by omega
    have hj : N - (k + 1) < N := by omega
    have hnext : N - (k + 1) + 1 = N - k := by omega
    simp only [tail, dite_eq_left hk', show N - 1 - k = N - (k + 1) by omega, ih hk'.le]
    rw [← Finset.insert_Ico_add_one_left_eq_Ico hj, hnext,
      Finset.sum_insert (by intro hmem; have := (Finset.mem_Ico.mp hmem).1; omega)]
    simp [Market.anchorAt, hj]

/-- The stationary quote is the explicit tail average in the manuscript. -/
theorem rest_eq_sum (m : Market N) (i : Fin N) :
    rest m i = (∑ j ∈ Finset.Ico i.val N, gap m j * m.anchorAt j) / m.weight i := by
  rw [rest, tail_eq_sum m (N - i.val) (by omega), show N - (N - i.val) = i.val by omega]

/-- A positive revision step keeps all quotes strictly below a cap above the anchors. -/
theorem revise_lt_cap (m : Market N) {h cap : ℝ} {p : Fin N → ℝ}
    (hh₀ : 0 < h) (hh₁ : h ≤ 1) (hp : Feasible m cap p)
    (hcap : ∀ i, m.anchor i < cap) (i : Fin N) : revise m h p i < cap := by
  rw [revise_eq]
  have hs := revise_self_weight_nonneg m i hh₀.le hh₁
  have hn := mul_nonneg hh₀.le (m.weight_nonneg (i.val + 1) i.isLt)
  have hg := mul_pos hh₀ (m.gap_pos i)
  have hsum : (1 - h * m.weight i) + h * m.weight (i.val + 1) + h * gap m i = 1 := by
    unfold gap
    ring
  by_cases hi : i.val + 1 < N
  · rw [nextQuote, dite_eq_left hi]
    calc
      _ < (1 - h * m.weight i) * cap + h * m.weight (i.val + 1) * cap +
          h * gap m i * cap := by
        exact add_lt_add_of_le_of_lt
          (add_le_add (mul_le_mul_of_nonneg_left (hp.1 i).2 hs)
            (mul_le_mul_of_nonneg_left (hp.1 ⟨i.val + 1, hi⟩).2 hn))
          (mul_lt_mul_of_pos_left (hcap i) hg)
      _ = cap := by rw [← add_mul, ← add_mul, hsum, one_mul]
  · have he := next_index_eq_exit hi
    have hs' : (1 - h * m.weight i) + h * gap m i = 1 := by
      simpa only [he, m.exit_weight, mul_zero, add_zero] using hsum
    rw [he, m.exit_weight, mul_zero, zero_mul, add_zero]
    calc
      _ < (1 - h * m.weight i) * cap + h * gap m i * cap :=
        add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hp.1 i).2 hs)
          (mul_lt_mul_of_pos_left (hcap i) hg)
      _ = cap := by rw [← add_mul, hs', one_mul]

/-- Feasible revisions are strictly ordered if the anchors are strictly ordered. -/
theorem revise_strictMono (m : Market N) {h cap : ℝ} {p : Fin N → ℝ}
    (hh₀ : 0 < h) (hh₁ : h ≤ 1) (hp : Feasible m cap p)
    (ha : StrictMono m.anchor) : StrictMono (revise m h p) := by
  cases N with
  | zero => intro i; exact Fin.elim0 i
  | succ n =>
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    exact revise_strict m hh₀ hh₁ hp ha i.castSucc (Nat.succ_lt_succ i.isLt)

end MobiusPricingGames.FinitePopulation
