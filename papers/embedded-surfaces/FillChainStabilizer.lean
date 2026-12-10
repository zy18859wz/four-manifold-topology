import FillChainHomology
import EmbeddedSurfaces.Surface.FillOrdered

/-! The actual labelled stabilizer has finite image in the automorphisms
of integral first homology. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Topology ContinuousMap CategoryTheory
namespace EmbeddedSurfaces.Geometry.Seed.FillChain
open Labels Integral
variable {X : Type} [TopologicalSpace X]

def hEquiv (e : X≃ₜX) : Homology 1 X ≃ₗ[ℤ] Homology 1 X where
  __ := hOne (e : C(X,X))
  invFun := hOne (e.symm : C(X,X))
  left_inv x := by
    change hOne _ (hOne _ x)=x
    rw [←hOne_comp,show (e.symm : C(X,X)).comp (e : C(X,X))=ContinuousMap.id X from ContinuousMap.ext e.symm_apply_apply,hOne_id]
  right_inv x := by
    change hOne _ (hOne _ x)=x
    rw [←hOne_comp,show (e : C(X,X)).comp (e.symm : C(X,X))=ContinuousMap.id X from ContinuousMap.ext e.apply_symm_apply,hOne_id]

def action (S : ClosedOriented 2) :
    MappingClass S →* (Homology 1 S.carrier ≃ₗ[ℤ] Homology 1 S.carrier) :=
  let A : positive S →* (Homology 1 S.carrier ≃ₗ[ℤ] Homology 1 S.carrier) :=
    { toFun f:=hEquiv f.val
      map_one' := LinearEquiv.ext (fun v => hOne_id v)
      map_mul' f h := LinearEquiv.ext (fun v => hOne_comp (h.val : C(S.carrier,S.carrier)) (f.val : C(S.carrier,S.carrier)) v) }
  QuotientGroup.lift _ A (by
    rintro f ⟨I,h0,h1⟩
    let H : (ContinuousMap.id S.carrier).Homotopy (f.val : C(S.carrier,S.carrier)) :=
      { toFun p := (I.atTime p.1).val p.2
        continuous_toFun := I.forward
        map_zero_left := fun _ => by rw [h0]; rfl
        map_one_left := fun _ => by rw [h1]; rfl }
    apply LinearEquiv.ext
    intro v
    exact (Integral.homotopy H v).symm.trans (hOne_id v))

private theorem circle_sign (e : Circle≃ₜCircle) :
    hOne (e : C(Circle,Circle)) generator=generator ∨ hOne (e : C(Circle,Circle)) generator= -generator := by
  let n:=circleWinding.symm.trans ((hEquiv e).trans circleWinding)
  obtain ⟨v,hv⟩:=n.surjective 1
  have prod : 1=v*n 1 := calc
    1 = n (v • (1:ℤ)) := by simpa using hv.symm
    _ = v*n 1 := by rw [map_zsmul,zsmul_eq_mul]; rfl
  have u : IsUnit (n 1) := isUnit_iff_dvd_one.mpr ⟨v,prod.trans (mul_comm ..)⟩
  rcases Int.isUnit_eq_one_or u with s|s
  · left; apply circleWinding.injective; rw [show circleWinding generator=1 from LinearEquiv.apply_symm_apply ..]; exact s
  · right; apply circleWinding.injective; rw [map_neg,show circleWinding generator=1 from LinearEquiv.apply_symm_apply ..]; exact s

private theorem reparameterize {c d : C(Circle,X)} (hc : IsEmbedding c) (hd : IsEmbedding d)
    (eqn : range c=range d) : ∃ e : Circle≃ₜCircle, c.comp (e : C(Circle,Circle))=d := by
  let e := (hd.toHomeomorph.trans (Homeomorph.setCongr eqn.symm)).trans hc.toHomeomorph.symm
  refine ⟨e,ContinuousMap.ext fun z => ?_⟩
  let q : range c := ⟨d z,eqn.symm ▸ mem_range_self z⟩
  exact congrArg Subtype.val (hc.toHomeomorph.apply_symm_apply q)

private theorem class_sign {S : ClosedOriented 2} (c : C(Circle,S.carrier)) (hc : IsEmbedding c)
    (f : positive S) (fixed : ∃ I : Family (positive S), I.atTime 0=1 ∧ f.val '' range c=(I.atTime 1).val '' range c) :
    hOne (f.val : C(S.carrier,S.carrier)) (hOne c generator)=hOne c generator ∨
    hOne (f.val : C(S.carrier,S.carrier)) (hOne c generator)= -hOne c generator := by
  obtain ⟨I,start,eqn⟩:=fixed
  let m : C(Circle,S.carrier) := ((I.atTime 1).val : C(S.carrier,S.carrier)).comp c
  let d : C(Circle,S.carrier) := (f.val : C(S.carrier,S.carrier)).comp c
  have same : range m=range d := by
    change range ((I.atTime 1).val ∘ c)=range (f.val ∘ c)
    rw [range_comp,range_comp]; exact eqn.symm
  obtain ⟨e,eqe⟩:=reparameterize ((I.atTime 1).val.isEmbedding.comp hc) (f.val.isEmbedding.comp hc) same
  let H : c.Homotopy m :=
    { toFun q:=(I.atTime q.1).val (c q.2)
      continuous_toFun := I.forward.comp (continuous_fst.prodMk (c.continuous.comp continuous_snd))
      map_zero_left := fun _ => by rw [start]; rfl
      map_one_left := fun _ => rfl }
  rw [←hOne_comp]
  change hOne d generator=_ ∨ hOne d generator=_
  rw [←eqe,hOne_comp,←Integral.homotopy H]
  rcases circle_sign e with s|s
  · exact Or.inl (congrArg (hOne c) s)
  · exact Or.inr ((congrArg (hOne c) s).trans (map_neg ..))

variable {g : ℕ} (o : Orientation 2 (surface g))
local notation "Σ₀" => orientedSurface g o

theorem sign_on_chain (q : stabilizer Σ₀ (ordered o)) (k : Fin (2*g)) :
    action Σ₀ q.val (hOne (curve k) generator)=hOne (curve k) generator ∨
    action Σ₀ q.val (hOne (curve k) generator)= -hOne (curve k) generator := by
  obtain ⟨f,ef⟩:=QuotientGroup.mk'_surjective (isotopicToOne (positive Σ₀)) q.val
  have mem : label o k∈ordered o := List.mem_ofFn.mpr ⟨k,rfl⟩
  have fix:=q.property (label o k) mem
  rw [←ef] at fix ⊢
  change (QuotientGroup.mk f : MappingClass Σ₀) • curveClass _ (Isotopy.image (S:=Σ₀) (curve k) (embedded k).isEmbedding)=_ at fix
  rw [class_smul] at fix
  obtain ⟨I,hI,hi⟩:=(curveClass_eq_iff Σ₀ _ _).mp fix.symm
  apply class_sign (S:=Σ₀) (curve k) (embedded k).isEmbedding f
  exact ⟨I,hI,congrArg Subtype.val hi.symm⟩

/-- The stabilizer may still contain elements of the Torelli group. -/
theorem finite_homology_image (hg : 0<g) :
    ((action Σ₀) '' (stabilizer Σ₀ (ordered o) : Set (MappingClass Σ₀))).Finite := by
  classical
  let T := (action Σ₀) '' (stabilizer Σ₀ (ordered o) : Set (MappingClass Σ₀))
  let v (k : Fin (2*g)) := hOne (curve k) generator
  have choices (a : T) (k : Fin (2*g)) : a.val (v k)=v k ∨ a.val (v k)= -v k := by
    obtain ⟨q,hq,eqn⟩:=a.property
    rw [←eqn]; exact sign_on_chain o ⟨q,hq⟩ k
  let code (a : T) (k : Fin (2*g)) : Bool := decide (a.val (v k)=v k)
  change Finite T
  apply Finite.of_injective code
  intro a b he
  have same (k) : a.val (v k)=b.val (v k) := by
    have ck := congrFun he k
    have iff : (a.val (v k)=v k) ↔ (b.val (v k)=v k) := by simpa only [code,decide_eq_decide] using ck
    by_cases h : a.val (v k)=v k
    · exact h.trans (iff.mp h).symm
    · exact ((choices a k).resolve_left h).trans ((choices b k).resolve_left (mt iff.mpr h)).symm
  apply Subtype.ext; apply LinearEquiv.ext
  intro x; obtain ⟨w,rfl⟩ := (Integral.bijective g hg).surjective x
  change a.val (∑ k,w k • v k)=b.val (∑ k,w k • v k)
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl; intro k _; rw [map_zsmul,map_zsmul,same]
end EmbeddedSurfaces.Geometry.Seed.FillChain
#print axioms EmbeddedSurfaces.Geometry.Seed.FillChain.sign_on_chain
#print axioms EmbeddedSurfaces.Geometry.Seed.FillChain.finite_homology_image
