import EmbeddedSurfaces.Geometry.SeedDiskAccess
import EmbeddedSurfaces.Geometry.SeedBoundaryBasis

/-! Based surface paths staying outside all prescribed annular bands except
for one positive traversal at a specified angle in the actual surgery chart. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Topology OAI.AlgebraicTopology.VanKampen
namespace EmbeddedSurfaces.Geometry.Seed.DiskItinerary
open DiskAccess DiskBicollar DiskDual
variable {g : ℕ} (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four)
variable (d : Fin g → ℝ) (hd : ∀ i, 0 < d i)
local notation "A" => annulus p L

def timeCoord (i : Fin g) (s : unitInterval) := (1-s.val)*(-d i)+s.val*d i

def track (i : Fin g) (z : Circle) : Path ((A i).symm (z,-d i)) ((A i).symm (z,d i)) where
  toFun s := (A i).symm (z,timeCoord d i s)
  continuous_toFun := by apply (write_cont p L i).comp; unfold timeCoord; fun_prop
  source' := by simp [timeCoord]
  target' := by simp [timeCoord]

theorem coordinate (i : Fin g) (z : Circle) (u : ℝ) :
    ((A i).symm (z,u)).val =
    DiskChart.forward i (Rim.Polar.beta (DiskChart.band i) u,Cycles.vector z) := by
  have h := Rim.annulusOfBlock_inverse _ (round_embedding p L g) _ (DiskChart.block_full i p L)
    (DiskChart.block_meets i p L) (z,u)
  change (Rim.puncture p L).symm (((A i).symm (z,u)).val,0) =
    DiskChart.block i p L (z,u,((0:ℝ):ℂ)) at h
  rw [DiskChart.block_formula,Rim.Polar.block_real] at h
  exact congrArg Prod.fst ((Rim.puncture p L).symm.injOn (by simp) (by simp) h)

private theorem in_side (i : Fin g) (z : Circle) (u : ℝ) :
    BoundaryDual.inclusion ((A i).symm (z,u)) ∈ side i := by
  have hw : Rim.Polar.beta (DiskChart.band i) u ∈ interval i := by
    have h := Rim.Polar.beta_mem (DiskChart.band_pos i) u
    rw [Metric.mem_ball,Real.dist_0_eq_abs,abs_lt] at h
    exact h
  let w : closedDisk := ⟨Cycles.vector z,(Cycles.vector_sq z).le⟩
  have ht := (DiskChart.chart i).map_source (source_full i _ hw w)
  change ((A i).symm (z,u)).val ∈ (DiskChart.chart i).target ∧
    ((A i).symm (z,u)).val.1 - center i ∈ interval i
  rw [coordinate]
  refine ⟨ht,?_⟩
  change center i + _ - center i ∈ interval i
  simpa only [add_sub_cancel_left] using hw

private theorem beta_apply (i : Fin g) (u : ℝ) : Rim.Polar.beta (DiskChart.band i) u =
    DiskChart.band i * ((Real.sqrt (1+‖u‖^2))⁻¹ * u) := by
  unfold Rim.Polar.beta OpenPartialHomeomorph.univBall
  rw [dif_pos (DiskChart.band_pos i)]
  change DiskChart.band i • ((Real.sqrt (1+‖u‖^2))⁻¹ • u) + (0:ℝ) = _
  simp

include hd in
theorem track_disk (i j : Fin g) (z : Circle) (s : unitInterval) :
    (track p L d i z s).val ∈ range (VerticalDisk.diskMap j) ↔ j = i ∧ s.val = 1/2 := by
  by_cases h : i = j
  · subst j
    rw [and_iff_right rfl]
    change (BoundaryDual.inclusion ((A i).symm (z,timeCoord d i s))).val ∈ _ ↔ _
    rw [mem_disk_iff i (in_side p L i z _)]
    change ((A i).symm (z,timeCoord d i s)).val.1 = center i ↔ _
    rw [coordinate]
    change center i + Rim.Polar.beta _ (timeCoord d i s) = center i ↔ _
    rw [beta_apply]
    have hs : 0 < Real.sqrt (1+‖timeCoord d i s‖^2) := by positivity
    simp only [add_eq_left,mul_eq_zero,(DiskChart.band_pos i).ne', false_or,inv_eq_zero,hs.ne']
    unfold timeCoord
    constructor
    · intro hh
      have he : (2*s.val - 1)*d i = 0 := by nlinarith only [hh]
      have hz := (mul_eq_zero.mp he).resolve_right (hd i).ne'
      linarith
    · rintro hh; rw [hh]; ring
  · simp only [Ne.symm h,false_and,iff_false]
    rintro ⟨v,hv⟩
    have e : (⟨_,VerticalDisk.in_body j v⟩ : body g) = BoundaryDual.inclusion (track p L d i z s) := Subtype.ext hv
    exact Set.disjoint_left.mp (side_disjoint h) (in_side p L i z _) (e ▸ disk_mem j v)

theorem track_other {i j : Fin g} (h : i ≠ j) (z : Circle) (s : unitInterval) :
    track p L d i z s ∉ (A j).source :=
  fun hs => Set.disjoint_left.mp (DiskAccess.disjoint p L h) (in_source p L i _) hs

private theorem atEnd (i : Fin g) (z : Circle) {u : ℝ} (hu : d i ≤ |u|) :
    (A i).symm (z,u) ∈ outside p L d := by
  intro j hj
  have e : i = j := by
    by_contra hn
    exact Set.disjoint_left.mp (DiskAccess.disjoint p L hn) (in_source p L i _) hj
  subst j
  rwa [read_write]

def entry (i : Fin g) (z : Circle) : outside p L d :=
  ⟨(A i).symm (z,-d i),atEnd p L d i z (by simpa using le_abs_self (d i))⟩
def exitPoint (i : Fin g) (z : Circle) : outside p L d :=
  ⟨(A i).symm (z,d i),atEnd p L d i z (le_abs_self _)⟩

def access (a b : outside p L d) : Path a b := by
  letI := outside_connected p L hd
  exact PathConnectedSpace.somePath a b

def loop (q : outside p L d) (i : Fin g) (z : Circle) : Path q.val q.val :=
  ((access p L d hd q (entry p L d i z)).map continuous_subtype_val).trans
    ((track p L d i z).trans ((access p L d hd q (exitPoint p L d i z)).map continuous_subtype_val).symm)

def toCut : C(outside p L d, cutSet g) :=
  ⟨fun q => ⟨BoundaryDual.inclusion q.val,outside_clean p L hd q.property⟩,
    by apply Continuous.subtype_mk; exact BoundaryDual.inclusion.continuous.comp continuous_subtype_val⟩

private def port (i : Fin g) (z : Circle) (b : Bool) : overlap i b := by
  let u := if b then -(d i) else d i
  refine ⟨BoundaryDual.inclusion ((A i).symm (z,u)),(in_side p L i z u).1,?_⟩
  have hb := (in_side p L i z u).2
  change ((A i).symm (z,u)).val.1-center i ∈ interval i at hb
  change ((A i).symm (z,u)).val.1-center i ∈ halfInterval i b
  rw [coordinate] at hb ⊢
  change center i + Rim.Polar.beta _ u - center i ∈ halfInterval i b
  rw [add_sub_cancel_left]
  change center i + Rim.Polar.beta _ u - center i ∈ interval i at hb
  rw [add_sub_cancel_left] at hb
  cases b
  · refine ⟨?_,hb.2⟩
    change 0 < Rim.Polar.beta _ (d i)
    rw [beta_apply]; exact mul_pos (DiskChart.band_pos i) (mul_pos (by positivity) (hd i))
  · refine ⟨hb.1,?_⟩
    change Rim.Polar.beta _ (-d i) < 0
    rw [beta_apply]
    exact mul_neg_of_pos_of_neg (DiskChart.band_pos i) (mul_neg_of_pos_of_neg (by positivity) (neg_lt_zero.mpr (hd i)))

/-- These access paths avoid the interiors of *all* the prescribed bands.
For every external angle their single traversal has the same explicit word. -/
theorem inclusion_loop (q : outside p L d) (i : Fin g) (z : Circle) :
    RimIncidence.onLoops BoundaryDual.inclusion q.val (toLoop (.mk (loop p L d hd q i z))) =
    dual (toCut p L d hd q) i := by
  let P := cover g (toCut p L d hd q)
  letI : SimplyConnectedSpace P.U := inferInstanceAs (SimplyConnectedSpace (cutSet g))
  letI : SimplyConnectedSpace (P.V i) := inferInstanceAs (SimplyConnectedSpace (side i))
  let a := (.mk (access p L d hd q (entry p L d i z)) : Arrow _ _).map (toCut p L d hd)
  let b := (.mk (access p L d hd q (exitPoint p L d i z)) : Arrow _ _).map (toCut p L d hd)
  let c : Path (P.rightInclusion i true (port p L d hd i z true))
      (P.rightInclusion i false (port p L d hd i z false)) := {
    toFun := fun s => ⟨BoundaryDual.inclusion (track p L d i z s),in_side p L i z _⟩
    continuous_toFun := (BoundaryDual.inclusion.continuous.comp (track p L d i z).continuous).subtype_mk _
    source' := Subtype.ext (congrArg BoundaryDual.inclusion (track p L d i z).source)
    target' := Subtype.ext (congrArg BoundaryDual.inclusion (track p L d i z).target) }
  have h := BoundaryDual.traverse P i (port p L d hd i z true) (port p L d hd i z false) a b (.mk c)
  apply Eq.trans _ h
  apply congrArg toLoop
  change (Path.Homotopic.Quotient.mk (loop p L d hd q i z)).map BoundaryDual.inclusion = _
  erw [loop,Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm,map_trans,map_trans,map_rev]
  rfl

def generators (q : outside p L d) (z : Fin g → Circle) : FreeGroup (Fin g) →* Loops (surface g) q.val :=
  FreeGroup.lift (fun i => toLoop (.mk (loop p L d hd q i (z i))))

theorem left_inverse (q : outside p L d) (z : Fin g → Circle) :
    Function.LeftInverse ((diskWord (toCut p L d hd q)).comp (RimIncidence.onLoops BoundaryDual.inclusion q.val))
      (generators p L d hd q z) := by
  have h : ((diskWord (toCut p L d hd q)).comp (RimIncidence.onLoops BoundaryDual.inclusion q.val)).comp
      (generators p L d hd q z) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom; intro i
    change diskWord (toCut p L d hd q) (RimIncidence.onLoops BoundaryDual.inclusion q.val
      ((FreeGroup.lift _) (FreeGroup.of i))) = FreeGroup.of i
    erw [FreeGroup.lift_apply_of,inclusion_loop,word_dual]
  exact DFunLike.congr_fun h

end EmbeddedSurfaces.Geometry.Seed.DiskItinerary
