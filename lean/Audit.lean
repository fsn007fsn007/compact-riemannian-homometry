import Homometry.R5.A.Disproof

/-! Axiom audit for the release. Expected output for every line:
`depends on axioms: [propext, Classical.choice, Quot.sound]`. -/

#check @Homometry.R5.disproof
#print axioms Homometry.R5.disproof
#print axioms Homometry.R5.Final.not_statement_of
#print axioms Homometry.R5.C.euclideanTubeLemma
#print axioms Homometry.R5.C.near_critical_estimate
#print axioms Homometry.R5.D.riemannianTubeDeriv
#print axioms Homometry.R5.D.metricVolume_eq
#print axioms Homometry.R5.B.isIntrinsic_quotient
#print axioms Homometry.R5.B.measure_transfer
#print axioms Homometry.R5.B.preimage_cthickening_sphere
#print axioms Homometry.R5.B.discrete_sphere_card_eq
#print axioms Homometry.R5.B.quotientChartedSpace
#print axioms Homometry.R5.isIntrinsic_G
#print axioms Homometry.R5.partialInvG
#print axioms Homometry.R5.finrank_H3H3
#print axioms Homometry.R5.S.liftedSphereParam16
#print axioms Homometry.not_iso
#print axioms Homometry.rho_injective
#print axioms Homometry.main
