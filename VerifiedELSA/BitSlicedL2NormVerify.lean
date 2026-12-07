import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
ELSA checks an `L2` bound by exhibiting binary slack bits.

If `B_sq - ∑ g_j^2` equals `∑_{k < ell} 2^k · bit_k` with each `bit_k ∈ {0, 1}`,
the weighted sum is nonnegative, so the squared norm is at most `B_sq`.
When that slack and the maximum possible squared norm both sit strictly below
the field prime, a modular witness is an exact integer identity.
-/

namespace VerifiedELSA.BitSlicedL2NormVerify

/-- Binary digits make every place value `2^k · bit_k` nonnegative, hence so is their sum. -/
theorem validated_binary_bits_have_nonnegative_weighted_sum
    (ell : ℕ) (bit : ℕ → ℤ)
    (hbit : ∀ k ∈ Finset.range ell, bit k = 0 ∨ bit k = 1) :
    0 ≤ ∑ k ∈ Finset.range ell, (2 : ℤ) ^ k * bit k := by
  apply Finset.sum_nonneg
  intro k hk
  rcases hbit k hk with h0 | h1 <;> [rw [h0]; rw [h1]] <;> positivity

/-- Exact binary slack forces `∑ g_j^2 ≤ B_sq` over `ℤ`. -/
theorem slack_bit_decomposition_enforces_exact_l2_norm_bound
    (ell : ℕ) (bit : ℕ → ℤ) (B_sq l2Sum : ℤ)
    (hbit : ∀ k ∈ Finset.range ell, bit k = 0 ∨ bit k = 1)
    (hdecomp : B_sq - l2Sum = ∑ k ∈ Finset.range ell, (2 : ℤ) ^ k * bit k) :
    l2Sum ≤ B_sq := by
  have hnn := validated_binary_bits_have_nonnegative_weighted_sum ell bit hbit
  linarith

/-- A slack witness below the prime cannot wrap: the integer difference is strictly smaller than `p`.

`0 ≤ B_sq` is required. A negative bound can make `|B_sq - l2Sum - slackSum|` meet or exceed `p`
even when `maxL2 + 2^ell < p`. -/
theorem no_modular_wrap_when_max_possible_sum_plus_slack_below_prime_p
    (ell : ℕ) (B_sq l2Sum slackSum maxL2 p : ℤ)
    (hl2 : 0 ≤ l2Sum) (hmax : l2Sum ≤ maxL2)
    (hslack : 0 ≤ slackSum) (hslackLt : slackSum < (2 : ℤ) ^ ell)
    (hroom : maxL2 + (2 : ℤ) ^ ell < p)
    (hBnonneg : 0 ≤ B_sq) (hB : B_sq < (2 : ℤ) ^ ell) :
    |B_sq - l2Sum - slackSum| < p := by
  rw [abs_lt]
  constructor <;> linarith [pow_pos (by decide : (0 : ℤ) < 2) ell]

/-- The quadratic bit constraint `b * (1 - b) = 0` is exactly membership in `{0, 1}`. -/
theorem bit_quadratic_constraint_forces_zero_or_one (b : ℤ) :
    b * (1 - b) = 0 ↔ b = 0 ∨ b = 1 := by
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h0 | h1
    · left
      exact h0
    · right
      omega
  · intro h
    rcases h with rfl | rfl <;> ring

/-- Ten thousand coordinates of absolute value at most `1024`, plus 30 slack bits,
fit strictly inside the 61-bit Mersenne prime, so the norm check does not wrap. -/
theorem bounded_input_bits_bound_max_l2 :
    10000 * (1024 * 1024) + 2 ^ 30 < 2 ^ 61 - 1 := by
  decide

end VerifiedELSA.BitSlicedL2NormVerify
