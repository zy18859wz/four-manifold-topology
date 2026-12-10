import TowerAbelianization
import TowerSpectrum
import HNNInvariants

/-! Axiom dependencies of the phase-II group-theory developments. -/


-- PeripheralEdges
#print axioms EmbeddedSurfaces.PeripheralEdges.stabilizer_pair
#print axioms EmbeddedSurfaces.PeripheralEdges.product_vertex_pair

-- AmalgamCentralizer
#print axioms EmbeddedSurfaces.AmalgamCentralizer.conjugate_not_mem_edge
#print axioms EmbeddedSurfaces.AmalgamCentralizer.transporter_le
#print axioms EmbeddedSurfaces.AmalgamCentralizer.fixed_edge_centralizer
#print axioms EmbeddedSurfaces.AmalgamCentralizer.new_vertex_centralizer
#print axioms EmbeddedSurfaces.AmalgamCentralizer.rim_circle_centralizer

-- MarkedRecognition
#print axioms EmbeddedSurfaces.MarkedRecognition.Realizes
#print axioms EmbeddedSurfaces.MarkedRecognition.Realizes.map
#print axioms EmbeddedSurfaces.MarkedRecognition.recognizes_of_unique
#print axioms EmbeddedSurfaces.MarkedRecognition.vertex_center
#print axioms EmbeddedSurfaces.MarkedRecognition.product_realizes

-- ConcreteRimStep
#print axioms EmbeddedSurfaces.ConcreteRimStep.Pushout
#print axioms EmbeddedSurfaces.ConcreteRimStep.oldInc
#print axioms EmbeddedSurfaces.ConcreteRimStep.newInc
#print axioms EmbeddedSurfaces.ConcreteRimStep.oldVertex
#print axioms EmbeddedSurfaces.ConcreteRimStep.productVertex
#print axioms EmbeddedSurfaces.ConcreteRimStep.slope_identification
#print axioms EmbeddedSurfaces.ConcreteRimStep.meridian_identification
#print axioms EmbeddedSurfaces.ConcreteRimStep.infinite_order_of_edge
#print axioms EmbeddedSurfaces.ConcreteRimStep.realizes
#print axioms EmbeddedSurfaces.ConcreteRimStep.oldStage
#print axioms EmbeddedSurfaces.ConcreteRimStep.newStage
#print axioms EmbeddedSurfaces.ConcreteRimStep.step

-- MeridianConjugacy
#print axioms EmbeddedSurfaces.MeridianConjugacy.productVertex
#print axioms EmbeddedSurfaces.MeridianConjugacy.oldVertex
#print axioms EmbeddedSurfaces.MeridianConjugacy.left_iff
#print axioms EmbeddedSurfaces.MeridianConjugacy.right_iff

-- RecognitionVertices
#print axioms EmbeddedSurfaces.MarkedRecognition.Realizes.changeMeridian
#print axioms EmbeddedSurfaces.MarkedRecognition.Realizes.conjugate
#print axioms EmbeddedSurfaces.MarkedRecognition.Realizes.in_retract
#print axioms EmbeddedSurfaces.MarkedRecognition.eq_product_of_centralizer_le
#print axioms EmbeddedSurfaces.MarkedRecognition.marked_product_unique
#print axioms EmbeddedSurfaces.MarkedRecognition.labels_equivalent
#print axioms EmbeddedSurfaces.MarkedRecognition.Realizes.nonmetabelian
#print axioms EmbeddedSurfaces.MarkedRecognition.unconjugate_le
#print axioms EmbeddedSurfaces.MarkedRecognition.unique_of_localization
#print axioms EmbeddedSurfaces.MarkedRecognition.inherit_distinct_of_localization

-- HNNLongitude
#print axioms EmbeddedSurfaces.HNNLongitude.Cut
#print axioms EmbeddedSurfaces.HNNLongitude.Cut.extension
#print axioms EmbeddedSurfaces.HNNLongitude.cutInclusion
#print axioms EmbeddedSurfaces.HNNLongitude.curve
#print axioms EmbeddedSurfaces.HNNLongitude.crossing
#print axioms EmbeddedSurfaces.HNNLongitude.boundary_relation
#print axioms EmbeddedSurfaces.HNNLongitude.insert
#print axioms EmbeddedSurfaces.HNNLongitude.insert_vertex
#print axioms EmbeddedSurfaces.HNNLongitude.insert_crossing
#print axioms EmbeddedSurfaces.HNNLongitude.kill_insert
#print axioms EmbeddedSurfaces.HNNLongitude.slope
#print axioms EmbeddedSurfaces.HNNLongitude.Target
#print axioms EmbeddedSurfaces.HNNLongitude.i
#print axioms EmbeddedSurfaces.HNNLongitude.j
#print axioms EmbeddedSurfaces.HNNLongitude.longitude
#print axioms EmbeddedSurfaces.HNNLongitude.pushOff
#print axioms EmbeddedSurfaces.HNNLongitude.pushOff_on_cut
#print axioms EmbeddedSurfaces.HNNLongitude.pushOff_on_crossing
#print axioms EmbeddedSurfaces.HNNLongitude.creation
#print axioms EmbeddedSurfaces.HNNLongitude.collapse_pushOff

-- Rigidity
#print axioms EmbeddedSurfaces.AxisRigidity.lattice
#print axioms EmbeddedSurfaces.AxisRigidity.lattice_injective
#print axioms EmbeddedSurfaces.AxisRigidity.stabilizer_eq_lattice
#print axioms EmbeddedSurfaces.AxisRigidity.transporter_and_centralizer
#print axioms EmbeddedSurfaces.AxisRigidity.powers_on_axis_of_rootFree
#print axioms EmbeddedSurfaces.AxisRigidity.axis_criterion
#print axioms EmbeddedSurfaces.PeripheralEdges.bassSerre_dart_pair

-- TreeClassification
#print axioms EmbeddedSurfaces.TreeClassification.hyperbolic_metabelian
#print axioms EmbeddedSurfaces.TreeClassification.elliptic_alternatives
#print axioms EmbeddedSurfaces.TreeClassification.localizes
#print axioms EmbeddedSurfaces.TreeClassification.derived_edge_centralizer

-- ProductRecognition
#print axioms EmbeddedSurfaces.ProductRecognition.oldVertex
#print axioms EmbeddedSurfaces.ProductRecognition.productVertex
#print axioms EmbeddedSurfaces.ProductRecognition.coreMeridian
#print axioms EmbeddedSurfaces.ProductRecognition.productMark
#print axioms EmbeddedSurfaces.ProductRecognition.Conditions
#print axioms EmbeddedSurfaces.ProductRecognition.nonmetabelian_of_not_solvable
#print axioms EmbeddedSurfaces.ProductRecognition.conditions_of_knot_facts
#print axioms EmbeddedSurfaces.ProductRecognition.canonical_realizes
#print axioms EmbeddedSurfaces.ProductRecognition.localizes
#print axioms EmbeddedSurfaces.ProductRecognition.unique_class
#print axioms EmbeddedSurfaces.ProductRecognition.inherit_distinct
#print axioms EmbeddedSurfaces.ProductRecognition.recognizes
#print axioms EmbeddedSurfaces.ProductRecognition.unique_descent
#print axioms EmbeddedSurfaces.ProductRecognition.conditions_of_axis
#print axioms EmbeddedSurfaces.ProductRecognition.recognized_step

-- RecognizedTower
#print axioms EmbeddedSurfaces.RecognizedTower.MarkedGroup
#print axioms EmbeddedSurfaces.RecognizedTower.State
#print axioms EmbeddedSurfaces.RecognizedTower.State.toStage
#print axioms EmbeddedSurfaces.RecognizedTower.Surgery
#print axioms EmbeddedSurfaces.RecognizedTower.Surgery.result
#print axioms EmbeddedSurfaces.RecognizedTower.Absent
#print axioms EmbeddedSurfaces.RecognizedTower.Surgery.absent_after
#print axioms EmbeddedSurfaces.RecognizedTower.Surgery.present_after
#print axioms EmbeddedSurfaces.RecognizedTower.History
#print axioms EmbeddedSurfaces.RecognizedTower.DistinctLabels
#print axioms EmbeddedSurfaces.RecognizedTower.History.absent
#print axioms EmbeddedSurfaces.RecognizedTower.History.toReverse
#print axioms EmbeddedSurfaces.RecognizedTower.History.recover
#print axioms EmbeddedSurfaces.RecognizedTower.no_marked_isomorphism_of_present_absent
#print axioms EmbeddedSurfaces.RecognizedTower.distinguish_terminal

-- PreliminarySpectrum
#print axioms EmbeddedSurfaces.PreliminarySpectrum.disk
#print axioms EmbeddedSurfaces.PreliminarySpectrum.rim
#print axioms EmbeddedSurfaces.PreliminarySpectrum.absent_in_knot
#print axioms EmbeddedSurfaces.PreliminarySpectrum.absent_in_disk
#print axioms EmbeddedSurfaces.PreliminarySpectrum.Preparation
#print axioms EmbeddedSurfaces.PreliminarySpectrum.Different
#print axioms EmbeddedSurfaces.PreliminarySpectrum.Preparation.absent
#print axioms EmbeddedSurfaces.PreliminarySpectrum.absent_in_abelian
#print axioms EmbeddedSurfaces.PreliminarySpectrum.recover_after_preparation

-- OldCentralizers
#print axioms EmbeddedSurfaces.ProductRecognition.persistent_centralizer
#print axioms EmbeddedSurfaces.ProductRecognition.persist_pair

-- TowerSpectrum
#print axioms EmbeddedSurfaces.TowerSpectrum.Block
#print axioms EmbeddedSurfaces.TowerSpectrum.Block.realizes
#print axioms EmbeddedSurfaces.TowerSpectrum.Block.recognizes_in_meridian_centralizer
#print axioms EmbeddedSurfaces.TowerSpectrum.Block.centralizer_of_central
#print axioms EmbeddedSurfaces.TowerSpectrum.bornAt
#print axioms EmbeddedSurfaces.TowerSpectrum.born
#print axioms EmbeddedSurfaces.TowerSpectrum.extendAt
#print axioms EmbeddedSurfaces.TowerSpectrum.extend
#print axioms EmbeddedSurfaces.TowerSpectrum.RimHistory
#print axioms EmbeddedSurfaces.TowerSpectrum.RimHistory.absent_external
#print axioms EmbeddedSurfaces.TowerSpectrum.RimHistory.blocks
#print axioms EmbeddedSurfaces.TowerSpectrum.RimHistory.spectrum
#print axioms EmbeddedSurfaces.TowerSpectrum.spectrum_after_disks
#print axioms EmbeddedSurfaces.TowerSpectrum.underlyingHistory
#print axioms EmbeddedSurfaces.TowerSpectrum.blocks_at_every_stage

-- HNNSurgery
#print axioms EmbeddedSurfaces.RecognizedTower.hnnSurgery
#print axioms EmbeddedSurfaces.RecognizedTower.injective_hnn_pushOff

#print axioms EmbeddedSurfaces.HNNLongitude.pushOff_mem
#print axioms EmbeddedSurfaces.HNNLongitude.pushOff_mem_derived
#print axioms EmbeddedSurfaces.HNNLongitude.pushOff_commutes_meridian
#print axioms EmbeddedSurfaces.RecognizedTower.Surgery.meridian_nonabelian

#print axioms EmbeddedSurfaces.PositiveAbelianization.Generated
#print axioms EmbeddedSurfaces.PositiveAbelianization.equiv
#print axioms EmbeddedSurfaces.PositiveAbelianization.equiv_of
#print axioms EmbeddedSurfaces.PositiveAbelianization.ker_character
#print axioms EmbeddedSurfaces.PositiveAbelianization.of_equiv
#print axioms EmbeddedSurfaces.PositiveAbelianization.of_character_injective
#print axioms EmbeddedSurfaces.PositiveAbelianization.diagram
#print axioms EmbeddedSurfaces.PositiveAbelianization.disk
#print axioms EmbeddedSurfaces.PositiveAbelianization.rim
#print axioms EmbeddedSurfaces.PositiveAbelianization.unique_character
#print axioms EmbeddedSurfaces.TowerAbelianization.preparation
#print axioms EmbeddedSurfaces.TowerAbelianization.step
#print axioms EmbeddedSurfaces.TowerAbelianization.step_pushOff
#print axioms EmbeddedSurfaces.TowerAbelianization.history
#print axioms EmbeddedSurfaces.TowerAbelianization.markedEquiv
#print axioms EmbeddedSurfaces.TowerAbelianization.rimHistory
#print axioms EmbeddedSurfaces.TowerAbelianization.prepared_history
