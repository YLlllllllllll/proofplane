import ProofPlane.Laws
import ProofPlane.Network
import ProofPlane.Automata.CircuitBreaker
import ProofPlane.Automata.LeaseTable
import ProofPlane.Automata.BankerGate
import ProofPlane.Automata.ElasticController
import ProofPlane.Automata.RecoveryLatch
import ProofPlane.GlobalMeta
import ProofPlane.Reduction
import ProofPlane.ExportABI
import ProofPlane.Refinement
import ProofPlane.DistributedTrace

/-!
# ProofPlane.AxiomAudit — Mechanical Zero-Sorry / Zero-Custom-Axiom Kernel Audit

Every flagship theorem is audited with `#print axioms`.
A clean build MUST contain ONLY standard Lean foundational axioms
(`propext`, `Quot.sound`, `Classical.choice`) and **ZERO `sorryAx`**, **ZERO `Lean.trustCompiler`**.
-/

#print axioms ProofPlane.law2_stale_trace_noop
#print axioms ProofPlane.law3_bounded_convergence
#print axioms ProofPlane.law5_hysteresis_disjoint
#print axioms ProofPlane.Network.naive_keep_alive_leaks_kv
#print axioms ProofPlane.Network.fail_closed_prevents_cross_pairing
#print axioms ProofPlane.Network.restarted_incarnation_immune_to_old_failures
#print axioms ProofPlane.Automata.CircuitBreaker.open_immune_to_recordSuccess
#print axioms ProofPlane.Automata.CircuitBreaker.converges_to_closed_in_at_most_2_steps
#print axioms ProofPlane.Automata.LeaseTable.no_free_while_dma_inflight
#print axioms ProofPlane.Automata.LeaseTable.draining_completes_within_inflight_steps
#print axioms ProofPlane.Automata.BankerGate.empty_cluster_always_progresses
#print axioms ProofPlane.Automata.BankerGate.nonempty_admission_conserves_capacity
#print axioms ProofPlane.Automata.ElasticController.d_floor_preserved
#print axioms ProofPlane.Automata.ElasticController.expand_and_reclaim_mutually_exclusive
#print axioms ProofPlane.Automata.RecoveryLatch.transient_register_failure_recovers_on_retry
#print axioms ProofPlane.Automata.RecoveryLatch.converges_to_clean_serving_in_2_steps
#print axioms ProofPlane.GlobalMeta.M1_admission_and_breaker_joint_liveness
#print axioms ProofPlane.GlobalMeta.M2_elastic_and_recovery_joint_safety
#print axioms ProofPlane.GlobalMeta.M3_rdma_safety_and_cross_node_isolation
#print axioms ProofPlane.Reduction.catalog30_complete_and_all_6_laws_inhabited
#print axioms ProofPlane.Reduction.trophyWall26_all_6_laws_empirically_validated
#print axioms ProofPlane.Reduction.trophyWall40_all_6_laws_and_8_engines_validated
#print axioms ProofPlane.ExportABI.abi_banker_overflow_free_conservation
#print axioms ProofPlane.ExportABI.abi_cb_open_immune_to_success
#print axioms ProofPlane.ExportABI.abi_lease_no_free_while_inflight
#print axioms ProofPlane.ExportABI.abi_elastic_bad_deadband_holds
#print axioms ProofPlane.ExportABI.abi_latch_unreg_never_already_serving
#print axioms ProofPlane.Refinement.refine_banker_decide_exact
#print axioms ProofPlane.Refinement.refine_cb_allow
#print axioms ProofPlane.Refinement.refine_cb_record_success
#print axioms ProofPlane.Refinement.refine_lease_acquire
#print axioms ProofPlane.Refinement.refine_elastic_step_conservation_and_floor
#print axioms ProofPlane.Refinement.refine_latch_commit_clears_only_on_matching_gen
#print axioms ProofPlane.DistributedTrace.distributed_cluster_star_safety
#print axioms ProofPlane.DistributedTrace.distributed_cluster_star_epoch_monotone
#print axioms ProofPlane.DistributedTrace.distributed_cluster_client4xx_burst_invariant
