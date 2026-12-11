import SurfaceConcordance.SevenPatchAccess

/-! Transporting actual based core loops when the new surface departs
from the old one inside a disk. Equality is needed along representatives
of prescribed access classes, not over the replaced disk. -/
noncomputable section
namespace SurfaceConcordance.Band.Family
open Set Filter Topology Geometric Manifold CategoryTheory
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {S X Y W M : Type*} [TopologicalSpace S] [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace W] [TopologicalSpace M]
    {f : C(S,X)} {g : C(S,Y)} {s : S}
    {j : X → Y} {K : Set X} {B : Patch f} {B' : Patch g}
    {e : C(M × ℝ,X)} {b : Cylinder → M} {O : Set X}
    {t : FundamentalGroup X (f s)}

/-- The actual source path class, with both endpoints fixed. -/
def AccessOff (f : C(S,X)) (g : C(S,Y)) (j : X → Y) (s : S) (D : Set S) : Prop :=
  ∀ z,z ∉ D → ∀ η : Path s z,∃ ξ : Path s z,η.Homotopic ξ ∧
    ∀ r,j (f (ξ r)) = g (ξ r)

theorem CarriesLoops.after_disk (i : C(Y,W))
    {φ : FundamentalGroup X (f s) →* FundamentalGroup W (i (g s))}
    (h : CarriesLoops (i ∘ j) K φ) (sub : range f ⊆ K)
    {D : Set S} (hs : s ∉ D) (acc : AccessOff f g j s D) :
    surfaceHom (i.comp g) s (Path.refl _) = φ.comp (surfaceHom f s (Path.refl _)) := by
  rw [map_at_refl,map_at_refl]
  apply MonoidHom.ext
  intro a
  obtain ⟨p,hp⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
  obtain ⟨q,hq,eq⟩ := acc s hs p
  have r : a = FundamentalGroup.fromPath ⟦q⟧ :=
    End.ext (hp.symm.trans (Path.Homotopic.Quotient.eq.mpr hq))
  rw [r]
  exact (h (q.map f.continuous) (q.map (i.comp g).continuous)
    (fun t => sub (mem_range_self (q t))) (fun t => congrArg i (eq t))).symm

theorem CarriesLoops.subgroup_after_disk (i : C(Y,W))
    {φ : FundamentalGroup X (f s) →* FundamentalGroup W (i (g s))}
    (h : CarriesLoops (i ∘ j) K φ) (sub : range f ⊆ K)
    {D : Set S} (hs : s ∉ D) (acc : AccessOff f g j s D) :
    surfaceImage (i.comp g) s (Path.refl _) = (surfaceImage f s (Path.refl _)).map φ := by
  unfold surfaceImage
  rw [h.after_disk i sub hs acc]
  ext y
  exact ⟨by rintro ⟨x,rfl⟩; exact ⟨_,⟨x,rfl⟩,rfl⟩,by
    rintro ⟨_,⟨x,rfl⟩,rfl⟩; exact ⟨x,rfl⟩⟩

/-- Current surface and original surface can lie in different manifolds.
The comparison map is required to be continuous only on the patch.
The old based homotopy class of the access path is kept. -/
theorem CarriesLoops.core_after_disk (i : C(Y,W))
    {φ : FundamentalGroup X (f s) →* FundamentalGroup W (i (g s))}
    (h : CarriesLoops (i ∘ j) K φ)
    (cj : ∀ x ∈ range B.P, ContinuousAt j x) (sub : range f ⊆ K)
    {D : Set S} (away : Disjoint (range B.j) D) (acc : AccessOff f g j s D)
    (inside : range B.P ⊆ K) (carry : ∀ z,B'.P z = j (B.P z))
    [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X] [ChartedSpace (Euc 4) Y]
    (smooth : B'.Smooth) (adapt : Adapted B e b O)
    (core : IsCore e b (ContinuousMap.id _) f s (Path.refl _) t) :
    ∃ u : Scale, Adapted B' (readout B') (reference u) (range B'.P) ∧
      IsCore (readout B') (reference u) i g s (Path.refl _) (φ t) := by
  obtain ⟨u,hu,rad⟩ := adapt.radial
  obtain ⟨z,η,r,c,hr,hc,rfl⟩ := core
  let J := i ∘ j
  have cont (x) (hx : x ∈ range B.P) : ContinuousAt J x :=
    i.continuous.continuousAt.comp (cj x hx)
  have central (x : UnitAddCircle) (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) :
      e (b (x,v),0) ∈ range B.P ∧
      J (e (b (x,v),0)) = i (readout B' (reference u (x,v),0)) := by
    rw [← readout_radial hu rad x v hv]
    exact ⟨mem_range_self _,congrArg i (carry _).symm⟩
  have base := (central 0 0 (by norm_num)).2
  have rsub (v : I) : r v ∈ range B.P := by
    rw [hr]
    exact (central 0 (1-v.val) ⟨by linarith [v.property.2],by linarith [v.property.1]⟩).1
  have csub (v : I) : c v ∈ range B.P := by
    rw [hc]
    exact (central _ 0 (by norm_num)).1
  have zhit : f z ∈ range B.P := by simpa only [r.source,ContinuousMap.id_apply] using rsub 0
  obtain ⟨ξ,hom,agree⟩ := acc z (Set.disjoint_left.mp away (B.clean z zhit)) η
  have eqz : j (f z) = g z := by simpa only [ξ.target] using agree 1
  have eqs : j (f s) = g s := by simpa only [ξ.source] using agree 0
  let R := partialPath J (range B.P) cont r rsub (congrArg i eqz) base
  let C := partialPath J (range B.P) cont c csub base base
  refine ⟨u,adapt_readout smooth u hu,z,ξ,R,C,?_,?_,?_⟩
  · intro v
    change J (r v) = _
    rw [hr]
    exact (central 0 (1-v.val) ⟨by linarith [v.property.2],by linarith [v.property.1]⟩).2
  · intro v
    change J (c v) = _
    rw [hc]
    exact (central _ 0 (by norm_num)).2
  · let a := ((Path.refl (f s)).trans (η.map f.continuous)).trans r
    let k := ((Path.refl (f s)).trans (ξ.map f.continuous)).trans r
    have he : a.Homotopic k := ((Path.Homotopic.refl _).hcomp (hom.map f)).hcomp (.refl _)
    refine (congrArg φ (basedLoop_homotopy c he)).trans ?_
    have pa : Across J K (Path.refl (f s)) (Path.refl (i (g s))) :=
      fun _ => ⟨sub (mem_range_self s),congrArg i eqs⟩
    have pd : Across J K (ξ.map f.continuous) (ξ.map (i.comp g).continuous) :=
      fun v => ⟨sub (mem_range_self (ξ v)),congrArg i (agree v)⟩
    have rA : Across J K r R := fun v => ⟨inside (rsub v),rfl⟩
    have cA : Across J K c C := fun v => ⟨inside (csub v),rfl⟩
    have path := (pa.trans pd).trans rA
    exact h.based (path.trans cA) path

end SurfaceConcordance.Band.Family
