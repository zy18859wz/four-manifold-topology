import SurfaceConcordance.GlueSixCover
import SurfaceConcordance.ImageAction
import SurfaceConcordance.IndexTwo
import SurfaceConcordance.SevenPatchLoops

/-! The monodromy character of a genuine double cover, and the induced
group isomorphism of a deformation retraction. No orientation choice or
action of a given fundamental group is supplied as extra data. -/
noncomputable section
namespace SurfaceConcordance.DiskBundle
open Set Topology CategoryTheory Geometric
open Sum.Glue.Six (Bit oddBit odd_ne fixed_iff orbit_surjective onto_of_odd)
open scoped Classical
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {E B Z : Type*} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace Z]

theorem homotopy_identity {f : C(Z,Z)} (H : (ContinuousMap.id Z).Homotopy f) (z : Z) :
    Function.Bijective (FundamentalGroup.map f z) := by
  let a := FundamentalGroupoid.fromPath ⟦H.evalAt z⟧
  have eq (g : FundamentalGroup Z z) :
      g.asHom ≫ a = a ≫ (FundamentalGroup.map f z g).asHom := by
    have id (u : FundamentalGroup Z z) : FundamentalGroup.map (ContinuousMap.id Z) z u = u := by
      obtain ⟨q,hq⟩ := Path.Homotopic.Quotient.mk_surjective u.toPath
      rw [show u = FundamentalGroup.fromPath ⟦q⟧ from End.ext hq.symm]
      rfl
    have e := conjugate_eval z H g
    rw [id] at e
    exact e
  constructor
  · intro g h e
    apply End.ext
    exact (cancel_mono a).mp (by rw [eq,eq,e])
  · intro g
    let h : FundamentalGroup Z z := .of (a ≫ g.asHom ≫ inv a)
    refine ⟨h,End.ext ((cancel_epi a).mp ?_)⟩
    rw [← eq]
    change (a ≫ g.asHom ≫ inv a) ≫ a = _
    simp [Category.assoc]

theorem retraction_bijective (ρ : C(Z,B)) (σ : C(B,Z))
    (contract : (ContinuousMap.id Z).Homotopy (σ.comp ρ))
    (sec : ρ.comp σ = ContinuousMap.id B) (z : Z) :
    Function.Bijective (FundamentalGroup.map ρ z) := by
  have h := homotopy_identity contract z
  have r := homotopy_identity (f:=ρ.comp σ)
    (by rw [sec]; exact ContinuousMap.Homotopy.refl _) (ρ z)
  have s : Function.Injective (FundamentalGroup.map σ (ρ z)) := by
    intro g k q
    apply r.1
    rw [Qiao.map_comp,Qiao.map_comp,q]
  constructor
  · intro g k e
    apply h.1
    rw [Qiao.map_comp,Qiao.map_comp,e]
  · intro b
    obtain ⟨g,hg⟩ := h.2 (FundamentalGroup.map σ (ρ z) b)
    rw [Qiao.map_comp] at hg
    exact ⟨g,s hg⟩

theorem kernel_index {G : Type*} [Group G] (χ : G →* Bit) (onto : Function.Surjective χ) :
    χ.ker.index = 2 := by
  let e : χ.range ≃ Bit := Equiv.ofBijective (fun z => z.val)
    ⟨Subtype.val_injective,fun x => ⟨⟨x,onto x⟩,rfl⟩⟩
  rw [Subgroup.index_ker,Nat.card_congr e,Nat.card_eq_fintype_card]
  decide

/-- The character is zero in additive notation exactly for loops that
return the initial sheet. The other sheet is the deck image. -/
def sheetCharacter (π : C(E,B)) (cov : IsCoveringMap π)
    (τ : E → E)
    (fibers : ∀ e u, π u = π e → u = e ∨ u = τ e)
    (e : E) : FundamentalGroup B (π e) →* Bit where
  toFun g := if cov.monodromyPerm (π e) g ⟨e,rfl⟩ = ⟨e,rfl⟩ then 1 else oddBit
  map_one' := by simp
  map_mul' g h := by
    let m := cov.monodromyPerm (π e)
    let u : π ⁻¹' {π e} := ⟨e,rfl⟩
    have other (z : π ⁻¹' {π e}) (hz : z ≠ u) : z.val = τ e :=
      (fibers e z.val z.property).resolve_left (fun q => hz (Subtype.ext q))
    have exch (a : FundamentalGroup B (π e)) (ha : m a u ≠ u)
        (z : π ⁻¹' {π e}) (hz : z ≠ u) : m a z = u := by
      by_contra ne
      exact hz ((m a).injective (Subtype.ext ((other _ ne).trans (other _ ha).symm)))
    change (if m (g * h) u = u then (1:Bit) else oddBit) =
      (if m g u = u then 1 else oddBit) * (if m h u = u then 1 else oddBit)
    rw [map_mul,Equiv.Perm.mul_apply]
    by_cases h' : m h u = u
    · simp [h']
    by_cases g' : m g u = u
    · have ne : m g (m h u) ≠ u := fun p => h' ((m g).injective (p.trans g'.symm))
      simp [ne,h',g']
    rw [exch g g' _ h',ite_eq_left rfl,ite_eq_right g',ite_eq_right h']
    decide

theorem projected_cover_injective (π : C(E,B)) (cov : IsCoveringMap π) (e : E) :
    Function.Injective (FundamentalGroup.map π e) := by
  intro g k h
  exact End.ext (cov.injective_path_homotopic_map e e (congrArg (fun z => z.asHom) h))

theorem sheet_character_kernel [PathConnectedSpace E] (π : C(E,B)) (cov : IsCoveringMap π)
    (τ : E → E) (free : ∀ e, τ e ≠ e) (swap : ∀ e, π (τ e) = π e)
    (fibers : ∀ e u, π u = π e → u = e ∨ u = τ e)
    (e : E) :
    Function.Surjective (sheetCharacter π cov τ fibers e) ∧
    (FundamentalGroup.map π e).range = (sheetCharacter π cov τ fibers e).ker := by
  let u : π ⁻¹' {π e} := ⟨e,rfl⟩
  let v : π ⁻¹' {π e} := ⟨τ e,swap e⟩
  obtain ⟨g,eg⟩ := orbit_surjective π cov (x:=π e) u v
  have ne : cov.monodromyPerm (π e) g u ≠ u :=
    fun a => free e (congrArg Subtype.val (eg.symm.trans a))
  constructor
  · exact onto_of_odd _ g (ite_eq_right ne)
  · have eq : FundamentalGroup.mapOfEq π (rfl : π e = π e) = FundamentalGroup.map π e := by
      ext z
      rw [FundamentalGroup.mapOfEq_apply]
      exact Path.Homotopic.Quotient.cast_rfl_rfl _
    rw [← eq]
    ext z
    rw [← fixed_iff π cov (x:=π e) ⟨e,rfl⟩ z,MonoidHom.mem_ker]
    change cov.monodromyPerm (π e) z u = u ↔
      (if cov.monodromyPerm (π e) z u = u then (1:Bit) else oddBit) = 1
    split
    · exact iff_of_true (by assumption) rfl
    · exact iff_of_false (by assumption) odd_ne

end SurfaceConcordance.DiskBundle
