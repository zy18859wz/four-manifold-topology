import EmbeddedSurfaces.Geometry.RimNarrowSite
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Subpath

/-! Split the actual parametrized next curve at a unique transverse hit.
A derivative in the height coordinate gives the two endpoint signs. -/
noncomputable section
open Set Function Filter Topology ContinuousMap
open scoped unitInterval
namespace EmbeddedSurfaces.Geometry.Rim.History
variable {S : ClosedOriented 2} (A : Site S) {p : S.carrier} (γ : Path p p)
def Site.height (x : ℝ) : ℝ := (A.annulus (γ.extend x)).2

/-- Actual subpaths of the original oriented loop, in traversal order.
Only the derivative at the unique intersection is used. -/
theorem Site.transverse_segments (u : I) (left : 0<(u:ℝ)) (right : (u:ℝ)<1)
    (hit : ∀ t,γ t∈range (AnnularCut.core A.cylinder) ↔ t=u)
    {v : ℝ} (deriv : HasDerivAt (A.height γ) v (u:ℝ)) (positive : 0<v) :
    ∃ a b : I, a<u ∧ u<b ∧
      A.height γ a<0 ∧ 0<A.height γ b ∧
      (∀ t,(γ.subpath 0 a) t∉range (AnnularCut.core A.cylinder)) ∧
      (∀ t,(γ.subpath a b) t∈range A.cylinder) ∧
      (∀ t,(γ.subpath b 1) t∉range (AnnularCut.core A.cylinder)) ∧
      (((γ.subpath 0 a).trans (γ.subpath a b)).trans (γ.subpath b 1)).Homotopic (γ.subpath 0 1) := by
  obtain ⟨z,hz⟩ := (hit u).mpr rfl
  have gu : γ u∈A.annulus.source := hz ▸ A.annulus.map_target (A.full ▸ Set.mem_univ (z,(0:ℝ)))
  have h0 : A.height γ u=0 := by
    unfold Site.height; rw [γ.extend_extends',←hz]
    exact congrArg Prod.snd (A.annulus.right_inv (A.full ▸ Set.mem_univ (z,(0:ℝ))))
  have dom : ∀ᶠ t : ℝ in 𝓝 (u:ℝ),γ.extend t∈A.annulus.source :=
    (A.annulus.open_source.preimage γ.extend.continuous).mem_nhds (by simpa using gu)
  have slopePos := (hasDerivAt_iff_tendsto_slope.mp deriv).eventually (lt_mem_nhds positive)
  have nh := eventually_nhdsWithin_iff.mp slopePos
  obtain ⟨l,r,⟨lu,ur⟩,inside⟩ := (nh.and (dom.and (Ioo_mem_nhds left right))).exists_Ioo_subset
  let av:=(l+(u:ℝ))/2
  let bv:=((u:ℝ)+r)/2
  have la : av∈Ioo l r := ⟨by dsimp [av]; linarith,by dsimp [av]; linarith⟩
  have rb : bv∈Ioo l r := ⟨by dsimp [bv]; linarith,by dsimp [bv]; linarith⟩
  let a : I:=⟨av, (inside la).2.2.1.le,(inside la).2.2.2.le⟩
  let b : I:=⟨bv, (inside rb).2.2.1.le,(inside rb).2.2.2.le⟩
  have au : a<u := by change av<(u:ℝ); dsimp [av]; linarith
  have ub : u<b := by change (u:ℝ)<bv; dsimp [bv]; linarith
  have sa := (inside la).1 (show av≠(u:ℝ) from (show (a:ℝ)<u from au).ne)
  have sb := (inside rb).1 (show bv≠(u:ℝ) from (show (u:ℝ)<b from ub).ne')
  rw [slope_def_field,h0,sub_zero] at sa sb
  refine ⟨a,b,au,ub,?_,?_,?_,?_,?_,?_⟩
  · exact (div_pos_iff.mp sa).resolve_left (fun q=> (not_lt_of_ge (sub_nonpos.mpr (show av≤(u:ℝ) from au.le))) q.2) |>.1
  · exact (div_pos_iff.mp sb).resolve_right (fun q=> (not_lt_of_ge (sub_nonneg.mpr (show (u:ℝ)≤bv from ub.le))) q.2) |>.1
  · intro t ht
    have mem : (γ.subpath 0 a) t∈range (γ.subpath 0 a) := ⟨t,rfl⟩
    rw [γ.range_subpath_of_le 0 a a.property.1] at mem
    obtain ⟨w,hw,eqn⟩:=mem
    exact (not_le_of_gt au) ((hit w |>.mp (eqn ▸ ht)) ▸ hw.2)
  · intro t
    have mem : (γ.subpath a b) t∈range (γ.subpath a b) := ⟨t,rfl⟩
    rw [γ.range_subpath_of_le a b (au.trans ub).le] at mem
    obtain ⟨w,hw,eqn⟩:=mem
    have here := (inside (show (w:ℝ)∈Ioo l r from ⟨la.1.trans_le hw.1,lt_of_le_of_lt hw.2 rb.2⟩)).2.1
    rw [γ.extend_extends'] at here
    exact ⟨A.annulus (γ w),(A.annulus.left_inv here).trans eqn⟩
  · intro t ht
    have mem : (γ.subpath b 1) t∈range (γ.subpath b 1) := ⟨t,rfl⟩
    rw [γ.range_subpath_of_le b 1 b.property.2] at mem
    obtain ⟨w,hw,eqn⟩:=mem
    exact (not_le_of_gt ub) ((hit w |>.mp (eqn ▸ ht)) ▸ hw.1)
  · exact ((Path.Homotopic.subpath_trans_subpath γ 0 a b).hcomp (.refl _)).trans
      (Path.Homotopic.subpath_trans_subpath γ 0 b 1)

end EmbeddedSurfaces.Geometry.Rim.History
#print axioms EmbeddedSurfaces.Geometry.Rim.History.Site.transverse_segments
