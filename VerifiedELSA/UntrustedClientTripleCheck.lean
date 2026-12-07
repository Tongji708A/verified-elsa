import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Ring.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
ELSA (Rathee, Shen, Wagh, Popa, IEEE S&P 2023) client-dealt Beaver square correlation.

An untrusted client uploads additive shares of a gradient `x`, a claimed square
`sq = x * x + errSq`, a mask `a`, and a linear cross term `lin = a * x + errLin`.
The two servers sample a public challenge `r`, open `e = r * x - a`, and check the
SPDZ sacrifice identity

  `(r * x - a) * x = r * x * x - a * x`,

equivalently the residual `r * sq - lin - e * x`.
-/

namespace VerifiedELSA.UntrustedClientTripleCheck

variable {R F G : Type*}

/-- Opened mask difference `e = r * x - a`. -/
def openedMask (r x a : R) [Sub R] [Mul R] : R :=
  r * x - a

/-- Sacrifice residual `r * sq - lin - e * x` after the servers open `e`. -/
def sacrificeResidual [CommRing R] (r x a sq lin : R) : R :=
  let e := openedMask r x a
  r * sq - lin - e * x

/-- Honest client correlation: claimed square and linear term have zero error. -/
theorem honest_client_correlation_passes_sacrifice_with_zero_residual
    [CommRing R] (r x a : R) :
    let e := r * x - a
    r * (x * x) - (a * x) - e * x = (0 : R) := by
  dsimp
  ring

/-- A forged square and linear term leave residual `r * errSq - errLin`. -/
theorem forged_client_square_produces_residual_r_errSq_minus_errLin
    [CommRing R] (r x a errSq errLin : R) :
    let e := r * x - a
    r * (x * x + errSq) - (a * x + errLin) - e * x = r * errSq - errLin := by
  dsimp
  ring

/-- A nonzero square forgery is killed by every challenge except at most one. -/
theorem at_most_one_bad_challenge_r_lets_nonzero_square_forgery_escape
    [CommRing F] [IsDomain F] {errSq errLin : F} (herr : errSq ≠ 0)
    {r1 r2 : F} (hr_ne : r1 ≠ r2) :
    ¬ (r1 * errSq - errLin = 0 ∧ r2 * errSq - errLin = 0) := by
  intro ⟨h1, h2⟩
  have hsub : (r1 - r2) * errSq = 0 := by
    calc
      (r1 - r2) * errSq = (r1 * errSq - errLin) - (r2 * errSq - errLin) := by ring
      _ = 0 := by rw [h1, h2]; ring
  rcases mul_eq_zero.mp hsub with hr | he
  · exact hr_ne (sub_eq_zero.mp hr)
  · exact herr he

/-- Any candidate gradient is consistent with the opened mask by choosing `a' = r_x' - e`. -/
theorem opened_mask_e_hides_client_gradient_x_from_single_server
    [AddCommGroup G] (e r_x' : G) :
    let a' := r_x' - e
    r_x' - a' = e := by
  dsimp
  abel

/-- Local residual shares add to the residual of the summed client values. -/
theorem two_server_local_residual_shares_sum_to_global_residual
    [CommRing F] (r e x0 x1 sq0 sq1 lin0 lin1 : F) :
    (r * sq0 - lin0 - e * x0) + (r * sq1 - lin1 - e * x1)
      = r * (sq0 + sq1) - (lin0 + lin1) - e * (x0 + x1) := by
  ring

/-- The named residual agrees with the inline sacrifice expression. -/
theorem sacrificeResidual_eq_inline [CommRing R] (r x a sq lin : R) :
    sacrificeResidual r x a sq lin = r * sq - lin - openedMask r x a * x := by
  rfl

end VerifiedELSA.UntrustedClientTripleCheck
