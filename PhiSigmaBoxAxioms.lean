/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import PhiSigmaBox
import PhiSigmaBox.Box79.Main
import PhiSigmaBox.Semantics

#print axioms PhiSigmaBox.perm_sum_eq
#print axioms PhiSigmaBox.sum_sixDivisors
#print axioms PhiSigmaBox.mem_sixDivisors_iff
#print axioms PhiSigmaBox.six_lt_facts
#print axioms PhiSigmaBox.sixDivisors_nodup
#print axioms PhiSigmaBox.dvd_iff_isDivisorForm
#print axioms PhiSigmaBox.divisors_eq
#print axioms PhiSigmaBox.sixDivisors_perm
#print axioms PhiSigmaBox.sigma_eq
#print axioms PhiSigmaBox.totient_identity
#print axioms PhiSigmaBox.totient_eq
#print axioms PhiSigmaBox.totient_eq_expanded
#print axioms PhiSigmaBox.sumDivFrom_scan
#print axioms PhiSigmaBox.sumDivFrom_eq_sigma
#print axioms PhiSigmaBox.sumDivFrom_classify
#print axioms PhiSigmaBox.sumDivFrom_closed_form
#print axioms PhiSigmaBox.checkSigma_sound
#print axioms PhiSigmaBox.sigma_twelve
#print axioms PhiSigmaBox.isPrimeB_iff
#print axioms PhiSigmaBox.checkBox_sound
#print axioms PhiSigmaBox.demo_cert
#print axioms PhiSigmaBox.demo_phi_sigma_lt
#print axioms PhiSigmaBox.sigma_p2q
#print axioms PhiSigmaBox.sigma_p2q_eq_sigmaForm
#print axioms PhiSigmaBox.phi_p2q
#print axioms PhiSigmaBox.phi_p2q_eq_phiForm
#print axioms PhiSigmaBox.phi_rhs_gap
#print axioms PhiSigmaBox.phi_rhs_gap_nat
#print axioms PhiSigmaBox.jumps_iff_forms
#print axioms PhiSigmaBox.phi_rhs_gap_of_jump
#print axioms PhiSigmaBox.boxEmpty_iff
#print axioms PhiSigmaBox.Real.dfs_sound
#print axioms PhiSigmaBox.Real.good_of_final
#print axioms PhiSigmaBox.Real.boxEmpty_seven_of_dfs
#print axioms PhiSigmaBox.Real.boxEmpty_seventyone_of_dfs
#print axioms PhiSigmaBox.Real.cert_7_6
#print axioms PhiSigmaBox.Real.cert_7_7
#print axioms PhiSigmaBox.Real.cert_7_8
#print axioms PhiSigmaBox.Real.cert_71_6
#print axioms PhiSigmaBox.Real.cert_71_7
#print axioms PhiSigmaBox.Real.box_empty_7_6
#print axioms PhiSigmaBox.Real.box_empty_7_7
#print axioms PhiSigmaBox.Real.box_empty_7_8
#print axioms PhiSigmaBox.Real.box_empty_71_6
#print axioms PhiSigmaBox.Real.box_empty_71_7
#print axioms PhiSigmaBox.Real.B79.box_empty_7_9
#print axioms PhiSigmaBox.Semantics.intended_correspondence
#print axioms PhiSigmaBox.Semantics.formal_claim_holds
#print axioms PhiSigmaBox.Semantics.paper_claim_holds
