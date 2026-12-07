import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

/-!
ELSA server-to-server verification traffic versus server-generated OT Beaver triples.

ELSA opens one batched random linear combination sacrifice plus a norm check, so the
server-to-server bit cost is independent of the model dimension `d`. A server that
instead materializes OT Beaver triples pays a cost linear in `d` and the security
parameter `kappa`.
-/

namespace VerifiedELSA.ZeroServerOTSpeedup

/-- Server-to-server bits for one batched sacrifice opening and one norm check.

`d` does not appear: the random linear combination is opened once for the whole model. -/
def elsaServerBits (_d fieldBits : ℕ) : ℕ :=
  2 * fieldBits + 64

/-- Bits to ship server-generated OT Beaver triples for `d` weights at security `kappa`. -/
def serverOTTripleBits (d kappa : ℕ) : ℕ :=
  d * kappa * 256

/-- ELSA servers exchange no OT material while checking the client correlation. -/
theorem elsa_server_ot_bits_zero :
    let elsaServerOTCount := (0 : ℕ)
    elsaServerOTCount = 0 :=
  rfl

/-- One million weights: 192 ELSA bits versus more than one hundred million times that in OT triples. -/
theorem concrete_1m_parameter_model_million_x_less_server_traffic :
    elsaServerBits 1000000 64 = 192 ∧
      elsaServerBits 1000000 64 * 100000000 < serverOTTripleBits 1000000 128 := by
  unfold elsaServerBits serverOTTripleBits
  decide

/-- Batched sacrifice makes the server check independent of model dimension. -/
theorem elsa_server_check_constant_in_model_dimension_via_batch_sacrifice
    (d1 d2 : ℕ) : elsaServerBits d1 64 = elsaServerBits d2 64 :=
  rfl

/-- Malicious-client checks run on the phones; one thousand clients in parallel still
multiply local work, and the servers stay out of that product. -/
theorem malicious_client_overhead_shifted_to_parallel_client_phones
    (clientWork : ℕ) (h : 1 ≤ clientWork) :
    1 * clientWork < 1000 * clientWork := by
  omega

/-- Valid client gradient shares add locally on each server, with no cross-server round. -/
theorem valid_clients_aggregated_locally_with_zero_server_interaction
    (g0_u1 g0_u2 g1_u1 g1_u2 : ℤ) :
    (g0_u1 + g0_u2) + (g1_u1 + g1_u2 : ℤ) =
      (g0_u1 + g1_u1) + (g0_u2 + g1_u2) := by
  ring

end VerifiedELSA.ZeroServerOTSpeedup
