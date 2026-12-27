# ZKProof

# Lean 4 formalization: zero-knowledge proofs and ZK-SNARK (Pinocchio)

Lean 4 formalization of proofs accompanying the master's thesis
*Modelowanie obwodów arytmetycznych dla systemów wiedzy zerowej*
(M. Jaruga, Warsaw University of Technology, 2026).

All proofs are complete (no `sorry`) and depend only on Lean's standard axioms
`propext`, `Classical.choice` and `Quot.sound`.

## Contents (`ZKThesis.lean`)

| Topic | Main results |
|---|---|
| Repetition (Remark 2.8) | `wins_le`: k-bounded rounds give at most kⁿ winning challenge sequences, also for adaptive provers |
| Isomorphism protocol (Ex. 2.14), for any group action | `completeness`, `special_soundness`, `soundness`, `simEquiv`, `sim_success_half` |
| Zero knowledge for NP (Thm 2.21, simplified) | `NP.np_has_zero_knowledge_proof` |
| Quadratic arithmetic programs | `sat_iff_dvd`, `point_check_soundness` |
| Pinocchio, verified in the exponent | `pairing_check`, `pinocchio_completeness`, `perfect_zk`, `zero_proof_accepted` |
