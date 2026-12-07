# Verified ELSA Asymmetric-Trust Malicious Federated Aggregation in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-elsa/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-elsa/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *ELSA: Secure Aggregation for Federated Learning with Malicious Actors* by Mayank Rathee, Conghao Shen, Sameer Wagh, and Raluca Ada Popa (44th IEEE Symposium on Security and Privacy — S&P 2023, pp. 1961–1979), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **ELSA** (20 machine-checked declarations across 4 modules, kernel trust level 0):

- **Client-Dealt Beaver Sacrifice Soundness (`UntrustedClientTripleCheck.lean`)**: Proves that checking `r · c_x - c_check` against opened `e = r · x - a` catches ANY forged client square/product `c_x = x^2 + err` (`err ≠ 0`) unless the client guessed the servers' post-upload random challenge `r` (`1 / |𝔽|` soundness error)!
- **`0`-OT Server Aggregation Speedup (`ZeroServerOTSpeedup.lean`)**: Proves server-to-server communication per `d`-parameter client update drops from `O(d · κ)` OT bits to `O(1)` ring elements (or `O(log d)` batch check) while client privacy holds against `1` corrupt server!
- **Nonnegative Slack Bit-Decomposition `L2` Check (`BitSlicedL2NormVerify.lean`)**: Proves over `ℤ` that if `B^2 - ∑_{j < d} g_j^2 = ∑_{k < ℓ} 2^k bit_k` with `∀ k, bit_k ∈ {0, 1}`, then `∑_{j < d} g_j^2 ≤ B^2` (`nonnegativity of binary expansion` — zero negative wrap forgery over prime field `p > 2^{ℓ+1}`!).
- **Fake-Triple Poisoning Forgery & Sacrifice Catch Counterexample (`ELSASoundnessExtractor.lean`)**: Proves how a malicious client without ELSA's sacrifice check could deal false square shares `s_0 + s_1 = g^2 - 10^8` to disguise a poisoned gradient `g = 10^4` as `‖g‖_2^2 = 0 ≤ B^2`, and proves why `err_c + r · err_lin ≠ 0` exposes the cheat!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| ELSA's core architectural flip: instead of the 2 servers running expensive OT/HE to generate Beaver triples for `L2`-norm checking, the *untrusted client* deals its own correlated randomness `(a, b, c)` and the 2 servers verify `c = a · b` in 2 field elements! | `honest_client_correlation_passes_sacrifice_with_zero_residual`, `forged_client_square_produces_residual_r_errSq_minus_errLin`, `at_most_one_bad_challenge_r_lets_nonzero_square_forgery_escape`, `opened_mask_e_hides_client_gradient_x_from_single_server`, `two_server_local_residual_shares_sum_to_global_residual`, `sacrificeResidual_eq_inline` | [`UntrustedClientTripleCheck.lean`](VerifiedELSA/UntrustedClientTripleCheck.lean) |
| Eliminating server-to-server OT/Beaver generation (`0` server OT bits vs Prio/RoFL/MPC heavy server preprocessing, `8×–30×` faster end-to-end FL aggregation!) | `elsa_server_ot_bits_zero`, `concrete_1m_parameter_model_million_x_less_server_traffic`, `elsa_server_check_constant_in_model_dimension_via_batch_sacrifice`, `malicious_client_overhead_shifted_to_parallel_client_phones`, `valid_clients_aggregated_locally_with_zero_server_interaction` | [`ZeroServerOTSpeedup.lean`](VerifiedELSA/ZeroServerOTSpeedup.lean) |
| Verifying `‖g_u‖_2^2 ≤ B^2` via authenticated bit-shares `B^2 - ∑ g_{u,j}^2 = ∑_{k < ℓ} 2^k · bit_k` where each `bit_k · (1 - bit_k) = 0`! | `validated_binary_bits_have_nonnegative_weighted_sum`, `slack_bit_decomposition_enforces_exact_l2_norm_bound`, `no_modular_wrap_when_max_possible_sum_plus_slack_below_prime_p`, `bit_quadratic_constraint_forces_zero_or_one`, `bounded_input_bits_bound_max_l2` | [`BitSlicedL2NormVerify.lean`](VerifiedELSA/BitSlicedL2NormVerify.lean) |
| Malicious client dealing fake Beaver triple `c' = a · b + δ` (`δ ≠ 0`) to pass an oversized poisoned gradient `‖g_adv‖_2^2 > B^2` — caught by ELSA's random challenge sacrifice check `(r · x - a)`! | `unchecked_client_square_shares_disguise_poisoned_gradient_as_zero_norm`, `elsa_sacrifice_check_catches_fake_zero_square_at_challenge_r`, `unbounded_field_coordinate_wraps_prime_p_to_fake_small_norm`, `colluding_two_servers_unmask_honest_gradient` | [`ELSASoundnessExtractor.lean`](VerifiedELSA/ELSASoundnessExtractor.lean) |

Total machine-checked declarations audited: **20** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Turning the Untrusted Client Into the Beaver-Triple Dealer Safely! ([`UntrustedClientTripleCheck.lean`](VerifiedELSA/UntrustedClientTripleCheck.lean))**:
   - **Open Problem During Verification**: In standard 2PC, letting a malicious party deal its own Beaver triples `(a, b, c)` is suicidal because the dealer knows `(a, b)` (breaking privacy!) AND can set `c ≠ a · b` (breaking soundness!). Why does it work in ELSA?
   - **Our Solution**: Because the triple `(a, b, c)` is ONLY used to check the **same client's own** input `g_u`! Knowing `(a, b)` reveals nothing about *other* clients' gradients, and setting `c ≠ a · b` is caught with probability `1 - 1/p` by the two servers' post-commit random linear sacrifice!
2. **Preventing Prime-Field Wrap-Around in `B^2 - ‖g‖_2^2 = ∑ 2^k b_k (mod p)` ([`BitSlicedL2NormVerify.lean`](VerifiedELSA/BitSlicedL2NormVerify.lean))**:
   - **Open Problem During Verification**: Over `𝔽_p`, if `‖g‖_2^2 > B^2` is huge (`B^2 - ‖g‖_2^2 ≡ small_positive mod p`), a poisoned vector could wrap modulo `p` into `[0, 2^ℓ)`!
   - **Our Solution**: Bounding each input coordinate `g_j` via `b_g`-bit shares (`|g_j| < 2^{b_g}`) ensures `d · 2^{2 b_g} + 2^ℓ < p`, making modular wrap algebraically impossible!

## Scope

This repository mechanizes ELSA's client-dealt Beaver triple sacrifice audit, zero-server-OT complexity, binary-slack `L2`-norm verification, and fake-square / modular-wrap poisoning counterexamples.

## Axiom Audit

[`VerifiedELSA/Audit/Axioms.lean`](VerifiedELSA/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedELSA/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_elsa,
  author       = {Xu, Hao},
  title        = {{Verified ELSA}: A {Lean~4} Formalization of Client-Generated Untrusted Beaver-Triple L2-Norm Audits, Zero-Server-MPC Fast Two-Server Aggregation, Boolean-to-Arithmetic Bit-Share Verification, and Corrupted-Client-Triple Forgery Detection},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-elsa}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *ELSA: Secure Aggregation for Federated Learning with Malicious Actors* by Mayank Rathee, Conghao Shen, Sameer Wagh, and Raluca Ada Popa (44th IEEE Symposium on Security and Privacy — S&P 2023, pp. 1961–1979). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
