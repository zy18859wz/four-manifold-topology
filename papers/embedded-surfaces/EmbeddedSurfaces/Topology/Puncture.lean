import EmbeddedSurfaces.Geometry.EquatorialComplement
import EmbeddedSurfaces.Topology.BasedNaturality
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-! Removing a chart centre in a four-dimensional open manifold.
The proof computes the punctured chart by the two-open van Kampen theorem. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
namespace EmbeddedSurfaces.Puncture
open Set OAI.AlgebraicTopology.VanKampen RimIncidence
open scoped OAI.AlgebraicTopology.VanKampen
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private theorem simply_of_loops [PathConnectedSpace X] (p : X) [Subsingleton (Loops X p)] :
    SimplyConnectedSpace X := by
  refine simply_connected_iff_loops_nullhomotopic.2 ⟨inferInstance, fun q γ => ?_⟩
  haveI : Subsingleton (FundamentalGroup X p) := MulOpposite.op_injective.subsingleton
  haveI : Subsingleton (FundamentalGroup X q) :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath p q)).symm.injective.subsingleton
  exact Quotient.exact (congrArg CategoryTheory.End.asHom
    (Subsingleton.elim (FundamentalGroup.fromPath (.mk γ)) (FundamentalGroup.fromPath (.mk (Path.refl q)))))

theorem union_simply (U V : Set X) (hu : IsOpen U) (hv : IsOpen V) (hc : U ∪ V = univ)
    [SimplyConnectedSpace U] [SimplyConnectedSpace V] [PathConnectedSpace ↥(U ∩ V)] :
    SimplyConnectedSpace X := by
  let x := Classical.choice (inferInstance : Nonempty ↥(U ∩ V))
  let P := TwoOpen.basedCover U V hu hv hc x
  letI : SimplyConnectedSpace P.U := inferInstanceAs (SimplyConnectedSpace U)
  letI : SimplyConnectedSpace (P.V ()) := inferInstanceAs (SimplyConnectedSpace V)
  have h : MonoidHom.id (Loops X P.basepoint) = 1 := by
    apply P.unique_lift
    · ext q; rw [Subsingleton.elim q 1]; simp
    · rintro ⟨⟩; ext q; rw [Subsingleton.elim q 1]; simp
    · rintro ⟨⟩ ⟨⟩; simp [P,TwoOpen.basedCover,OAI.AlgebraicTopology.VanKampen.StarCover.stableLetter,
        OAI.AlgebraicTopology.VanKampen.StarCover.connectingPath]
      rfl
  haveI : Subsingleton (Loops X P.basepoint) := ⟨fun a b =>
    (DFunLike.congr_fun h a).trans (DFunLike.congr_fun h b).symm⟩
  letI := P.connected
  exact simply_of_loops P.basepoint

abbrev Three := ℝ × ℝ × ℝ
abbrev Four := Three × ℝ

def normMap : C(Three,ℝ) := ⟨norm,continuous_norm⟩

/-- A puncture in affine four-space is simply connected. -/
theorem affine : SimplyConnectedSpace ({0}ᶜ : Set Four) := by
  let f := normMap
  have h := isPathConnected_compl_singleton_of_one_lt_rank (E := Three)
    (Module.one_lt_rank_of_one_lt_finrank (by simp [Module.finrank_prod])) 0
  have he : Equatorial.region f true = ({0}ᶜ : Set Three) := by ext; simp [Equatorial.region,f,normMap]
  haveI : PathConnectedSpace (Equatorial.region f true) := isPathConnected_iff_pathConnectedSpace.mp (he ▸ h)
  have hs : Equatorial.piece f true = Equatorial.upper f ∩ Equatorial.lower f := by
    ext x
    refine ⟨fun a => a.1, fun a => ⟨a,?_⟩⟩
    by_contra hn
    change ¬ 0 < ‖x.val.1‖ at hn
    have hz : x.val.1 = 0 := by simpa using hn
    have h₁ := a.1; have h₂ := a.2
    change -|‖x.val.1‖| < x.val.2 at h₁
    change x.val.2 < |‖x.val.1‖| at h₂
    simp [hz] at h₁ h₂
    linarith
  haveI : PathConnectedSpace ↥(Equatorial.upper f ∩ Equatorial.lower f) :=
    hs ▸ (Equatorial.pieceEquiv f true).symm.pathConnectedSpace
  letI := union_simply _ _ (Equatorial.open_upper f) (Equatorial.open_lower f) (Equatorial.halves_cover f)
  let e : Equatorial.Exterior f ≃ₜ ({0}ᶜ : Set Four) := @Homeomorph.setCongr Four _ {p : Four | f p.1 ≠ 0 ∨ p.2 ≠ 0} ({0}ᶜ : Set Four) (by
    ext x
    change (‖x.1‖ ≠ 0 ∨ x.2 ≠ 0) ↔ x ≠ (0,0)
    simp [Prod.ext_iff]
    tauto)
  exact e.symm.toHomotopyEquiv.simplyConnectedSpace

/-- Changing the basepoint inside the source preserves bijectivity of the induced map. -/
theorem all_basepoints [PathConnectedSpace X] (f : C(X,Y)) {p : X}
    (h : Function.Bijective (onLoops f p)) (q : X) : Function.Bijective (onLoops f q) := by
  let a : Arrow p q := .mk (PathConnectedSpace.somePath p q)
  let u := Based.equivalence (Homeomorph.refl X) a
  let v := Based.equivalence (Homeomorph.refl Y) (a.map f)
  have sq (x : Loops X q) : v (onLoops f q x) = onLoops f p (u x) := by
    apply toPathClass_injective
    change toPathClass (mapBasedLoops (ContinuousMap.id Y) (a.map f) (onLoops f q x)) = toPathClass (onLoops f p (mapBasedLoops (ContinuousMap.id X) a x))
    rw [toPathClass_mapBasedLoops]
    change _ = (toPathClass (mapBasedLoops (ContinuousMap.id X) a x)).map f
    rw [toPathClass_mapBasedLoops,map_trans,map_trans,map_rev]
    change a.map f ▷ (((toPathClass x).map f).map (ContinuousMap.id Y) ▷ _) = _
    rw [← Path.Homotopic.Quotient.map_comp,← Path.Homotopic.Quotient.map_comp]
    rfl
  have fn : (v ∘ onLoops f q) = (onLoops f p ∘ u) := funext sq
  apply (Function.Bijective.of_comp_iff' v.bijective _).mp
  rw [fn]
  exact h.comp u.bijective

/-- The actual inclusion of a punctured space induces an isomorphism whenever
the deleted point has a Euclidean four-dimensional open neighbourhood. -/
theorem inclusion [T1Space X] (p : X) (V : Set X) (hv : IsOpen V) (e : V ≃ₜ Four)
    (v : V) (hp : v.val = p) (hz : e v = 0) [PathConnectedSpace ({p}ᶜ : Set X)]
    (q : ({p}ᶜ : Set X)) : Function.Bijective (onLoops (into ({p}ᶜ : Set X)) q) := by
  let U := ({p}ᶜ : Set X)
  haveI : ContractibleSpace V := e.contractibleSpace
  let split : ↥(U ∩ V) ≃ₜ {w : V // w.val ∈ U} :=
    { toFun := fun x => ⟨⟨x.val,x.property.2⟩,x.property.1⟩
      invFun := fun w => ⟨w.val.val,w.property,w.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let d : ↥(U ∩ V) ≃ₜ ({0}ᶜ : Set Four) :=
    split.trans
      (e.subtype (p := fun w => w.val ∈ U) (q := fun w => w ∈ ({0}ᶜ : Set Four)) (by
        intro w; change w.val ≠ p ↔ e w ≠ 0
        rw [← hp, ← hz]; simp [Subtype.ext_iff]))
  haveI : SimplyConnectedSpace ({0}ᶜ : Set Four) := affine
  haveI : SimplyConnectedSpace ↥(U ∩ V) := d.toHomotopyEquiv.simplyConnectedSpace
  have hc : U ∪ V = univ := by
    apply eq_univ_iff_forall.mpr; intro x
    by_cases h : x = p
    · exact Or.inr (h ▸ hp ▸ v.property)
    · exact Or.inl h
  let x := Classical.choice (inferInstance : Nonempty ↥(U ∩ V))
  let P := TwoOpen.basedCover U V isOpen_compl_singleton hv hc x
  letI : SimplyConnectedSpace (P.V ()) := inferInstanceAs (SimplyConnectedSpace V)
  letI : SimplyConnectedSpace (P.E () ()) := inferInstanceAs (SimplyConnectedSpace ↥(U ∩ V))
  apply all_basepoints _ (p := P.center) _ q
  have eqn : (fun z : P.CenterGroup => P.fromU z) = fun z => onLoops (into U) P.center z :=
    funext (Based.based_refl _ _)
  change Function.Bijective (fun z : P.CenterGroup => onLoops (into U) P.center z)
  rw [← eqn]
  exact TwoOpen.inclusion_bijective P

/-- A single local chart at the deleted point suffices, regardless of its size. -/
theorem inclusion_chart [T1Space X] (p : X) (e : OpenPartialHomeomorph X Four) (hp : p ∈ e.source)
    [PathConnectedSpace ({p}ᶜ : Set X)] (q : ({p}ᶜ : Set X)) :
    Function.Bijective (onLoops (into ({p}ᶜ : Set X)) q) := by
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp e.open_target (e p) (e.map_source hp)
  let b : OpenPartialHomeomorph Four Four := .univBall (e p) r
  have bs (z : Four) : z ∈ b.source := by simp [b]
  have bh (z : Four) : b z ∈ e.target := sub (by simpa [b,OpenPartialHomeomorph.univBall_target _ hr] using b.map_source (bs z))
  let j := b.trans e.symm
  have js : j.source = univ := eq_univ_iff_forall.mpr fun z => ⟨bs z,bh z⟩
  let E := ((Homeomorph.Set.univ Four).symm.trans (Homeomorph.setCongr js.symm)).trans j.toHomeomorphSourceTarget
  have hj : (E 0).val = p := by change e.symm (b 0) = p; rw [show b 0 = e p from OpenPartialHomeomorph.univBall_apply_zero _ _]; exact e.left_inv hp
  exact inclusion p j.target j.open_target E.symm (E 0) hj (E.symm_apply_apply _) q

end EmbeddedSurfaces.Puncture
