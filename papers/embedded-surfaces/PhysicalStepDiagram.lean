import PhysicalSuccessorMeridian
import GeometricCutBasis
import EmbeddedSurfaces.Geometry.RimVerticalMeridian

/-! A local comparison of marked surgery vertices determines the entire next
exterior, its section and its based meridian. -/
noncomputable section
open Function Set OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
namespace EmbeddedSurfaces.Geometry.Rim.History
open NormalUpdate RimIncidence Amalgam RoofStep Cutoff SurgerySpan HNNLongitude
private theorem whole {P R G K H : Type} [Group P] [Group R] [Group G] [Group K] [Group H]
    (D : Data P R G K) (f g : P →* H) (u : H) (e : H →* D.Ambient)
    (inserted : Inserted D.cut D.pres f g u)
    (old : ∀ p,e (f p)=D.I (D.ρ p)) (lon : e u=D.L) :
    ∀ p,e (g p)=D.ψ p := by
  obtain ⟨hc,h⟩:=inserted
  have same : (e.comp g).comp D.pres.symm.toMonoidHom=D.ψ.comp D.pres.symm.toMonoidHom := by
    apply HNNExtension.hom_ext
    · apply MonoidHom.ext
      intro v
      let z:=D.pres.symm (HNNExtension.of v)
      have eqn : g z=f z := (DFunLike.congr_fun h _).trans (insert_vertex D.cut _ _ hc v)
      change e (g z)=D.ψ (cutInclusion D.cut D.pres v)
      exact (congrArg e eqn).trans ((old z).trans (pushOff_on_cut ..).symm)
    · have eqn : g D.t=f D.t*u := (DFunLike.congr_fun h _).trans (insert_crossing D.cut _ _ hc)
      change e (g D.t)=D.ψ D.t
      rw [eqn,map_mul,old,lon,D.push_crossing]
  intro p
  simpa only [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulEquiv.symm_apply_apply] using
    DFunLike.congr_fun same (D.pres p)

variable {S : ClosedOriented 2} {X : ClosedOriented 4} (B : Embedded S X) (A : Site S)
  (q : S.carrier) (θ : Circle) (a : Path q (entry (B.block A) A.cutoff θ)) (hq : q∈access (B.block A) A.cutoff)
local notation "c" => B.block A
local notation "s" => A.cutoff
local notation "oldAt" => oldMark c s B.tube (B.aligned A) θ a
local notation "N" => normalMark c s B.tube A.framed (B.aligned A) θ a hq
local notation "kμ" => meridian (s).normalCircle 1
local notation "m" => oldEdge c s
local notation "j" => RimSurgery.knotEdge kμ
local notation "u₀" => Seed.BasedDiskGroup.toCenter s (A.framed.constantLongitude 1)
local notation "f₀" => (left m j).comp ((oldAt).symm.toMonoidHom.comp (B.push q))
local notation "g₁" => (N).toMonoidHom.comp ((B.next A).push q)

theorem Embedded.next_diagram {R G K : Type} [Group R] [Group G] [Group K]
    [IsMulTorsionFree G] [IsMulTorsionFree K] (D : Data (Loops S.carrier q) R G K)
    (n : B.NormalizedAt q) (C : CutAt (Loops S.carrier q))
    (disj : Subgroup.zpowers D.cut.plus ⊓ Subgroup.zpowers D.cut.minus=⊥)
    (V : Exterior B q ≃* G) (F : Loops _ ((s).normalCircle 1) ≃* K)
    (oldμ : V (Boundary.meridian B.tube.boundary q)=D.a.meridian)
    (slope : V (oldAt (oldSlope c s))=D.ρ D.d)
    (oldρ : ∀ p,V (B.push q p)=D.ρ p) (knotμ : F kμ=D.b.meridian)
    (sign : ℤˣ) (lon : (F u₀)^(sign:ℤ)=D.ℓ^(D.ε:ℤ))
    (ins : Inserted D.cut D.pres f₀ g₁ ((right m j (u₀,1))^(sign:ℤ))) :
    ∃ E : Exterior (B.next A) q ≃* D.Ambient,
      E (Boundary.meridian (B.next A).tube.boundary q)=D.μ ∧
      ∀ p,E ((B.next A).push q p)=D.ψ p := by
  let U:=(oldAt).trans V
  let W:=F.prodCongr (MulEquiv.refl RimSurgery.Cyclic)
  have leftSq (x) : U (m x)=D.A x := by
    rw [old_edge_powers,map_mul,map_zpow,map_zpow]
    change V (oldAt (oldMeridian c s))^x.1.toAdd * V (oldAt (oldSlope c s))^x.2.toAdd=_
    rw [VerticalMeridian.oldMark_meridian,oldμ,slope]
    rfl
  have rightSq (x) : W (j x)=D.B x := by
    apply Prod.ext
    · change F (kμ^x.1.toAdd)=D.b.meridian^x.1.toAdd
      rw [map_zpow,knotμ]
    · rfl
  let J:=diagramEquiv m j D.A D.B U W (MulEquiv.refl _) leftSq rightSq
  have lmap (x) : J (left m j x)=D.I (U x) := by
    change congrMap m j D.A D.B U W (MulEquiv.refl _) leftSq rightSq (left m j x)=_
    unfold congrMap; rw [lift_left]; rfl
  have rmap (x) : J (right m j x)=D.J (W x) := by
    change congrMap m j D.A D.B U W (MulEquiv.refl _) leftSq rightSq (right m j x)=_
    unfold congrMap; rw [lift_right]; rfl
  have old (p) : J (f₀ p)=D.I (D.ρ p) := by
    change J (left m j ((oldAt).symm (B.push q p)))=_
    rw [lmap]; change D.I (V (oldAt ((oldAt).symm _)))=_
    rw [MulEquiv.apply_symm_apply,oldρ]
  have long : J ((right m j (u₀,1))^(sign:ℤ))=D.L := by
    rw [map_zpow,rmap]
    change (D.J (F u₀,1))^(sign:ℤ)=(D.J (D.ℓ,1))^(D.ε:ℤ)
    rw [←map_zpow,←map_zpow]
    apply congrArg D.J
    exact Prod.ext lon (by simp)
  have push:=whole D f₀ g₁ _ J.toMonoidHom ins old long
  have mark : J (right m j (kμ,1))=D.μ := by
    rw [rmap]; change D.J (F kμ,1)=D.J (D.b.meridian,1); rw [knotμ]
  have cross : D.IsCrossing D.t := ⟨1,Or.inl (by simp)⟩
  have derived (p) : D.ρ p∈commutator G := by
    rw [←oldρ,←map_commutator_of_surjective (f:=V.toMonoidHom) V.surjective]
    refine ⟨B.push q p,?_,rfl⟩
    rw [←Group.Abelianization.ker_of]
    exact n.choose_spec.2 p
  obtain ⟨inj,tests,_⟩:=D.carrier D.t cross disj derived
  have clean : PowerTransport.Clean D.μ (D.ψ D.t) := by
    refine ⟨D.output_central _,inj,fun i kpow hk y => ?_⟩
    obtain ⟨tr,cent⟩:=tests i kpow hk
    refine ⟨Set.ext_iff.mp tr y,?_⟩
    change Commute y (D.μ^i*D.ψ D.t^kpow) ↔ y∈(Alexander.Rim.oldEdge D.output.mark _ (D.output_central D.t)).range
    rw [←cent,Subgroup.mem_centralizer_singleton_iff]
  have localClean : PowerTransport.Clean (right m j (kμ,1)) (g₁ D.t) := by
    apply PowerTransport.pull J
    exact mark.symm ▸ (push D.t).symm ▸ clean
  have faith : Injective (B.push q) := fun x y h => D.faithful ((oldρ x).symm.trans ((congrArg V h).trans (oldρ y)))
  have exactμ:=B.next_meridian_of_clean A q θ a hq n faith C D.t localClean
  exact ⟨(N).trans J,(congrArg J exactμ).trans mark,push⟩

end EmbeddedSurfaces.Geometry.Rim.History
#print axioms EmbeddedSurfaces.Geometry.Rim.History.Embedded.next_diagram
