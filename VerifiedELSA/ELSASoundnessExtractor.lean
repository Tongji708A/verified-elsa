import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

/-!
ELSA (Rathee, Shen, Wagh, Popa, IEEE S&P 2023) soundness gaps when servers
trust client-dealt squares or drop the coordinate bit-bound.

A poisoned gradient `g_adv` can be paired with fake square shares that sum
inside the `L2` cap, so a check on the shares alone accepts a huge norm.
The sacrifice residual `r * sq - lin - (r * x - a) * x` is nonzero at every
nonzero challenge when the square error is nonzero and the linear error is zero.
A prime smaller than `d · maxCoord^2 + 2^ℓ` lets a large square wrap to a
short binary representative. Two additive shares of an honest gradient
recombine to the clear value.
-/

namespace VerifiedELSA.ELSASoundnessExtractor

/-- Fake square shares summing to `0` hide `g_adv = 10000` under cap `B_sq = 100`. -/
theorem unchecked_client_square_shares_disguise_poisoned_gradient_as_zero_norm :
    (10000 * 10000 > (100 : ℤ)) ∧ ((-50 + 50 : ℤ) ≤ 100) := by
  decide

/-- Sacrifice residual of a fake zero square is `-100000000 * r` and rejects every `r ≠ 0`. -/
theorem elsa_sacrifice_check_catches_fake_zero_square_at_challenge_r
    (r : ℤ) (hr : r ≠ (0 : ℤ)) :
    r * 0 - 0 - (r * 10000 - 0) * 10000 = -100000000 * r ∧
      -100000000 * r ≠ (0 : ℤ) := by
  constructor
  · ring
  · intro h
    apply hr
    omega

/-- `B_sq - g_adv^2 ≡ 11 (mod 101)` with bit pattern `1 + 2 + 8`, while `g_adv^2 > B_sq`. -/
theorem unbounded_field_coordinate_wraps_prime_p_to_fake_small_norm :
    ((10 - 10 * 10) - (1 + 2 + 8)) % 101 = (0 : ℤ) ∧ 10 * 10 > 10 := by
  decide

/-- Two colluding servers add their additive shares and recover the honest gradient. -/
theorem colluding_two_servers_unmask_honest_gradient (g s0 : ℤ) :
    (s0 + (g - s0) : ℤ) = g := by
  ring

end VerifiedELSA.ELSASoundnessExtractor
