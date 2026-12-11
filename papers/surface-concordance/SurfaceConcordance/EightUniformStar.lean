import SurfaceConcordance.EightUniformAlign

/-! Carry the collapse through exactly the disk motions and the closed
star reassociation of the pair-dependent construction. -/
noncomputable section
namespace SurfaceConcordance.Sum.Glue.Six.History
open Geometric Set Topology Manifold SmoothInterior DiskBundle
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.concreteInstances false
variable {k : ℕ} {Z X Y : Type} [TopologicalSpace Z] [TopologicalSpace X] [TopologicalSpace Y]

def StarPinch {k : ℕ} {P : Fin k → Type} [∀ i,TopologicalSpace (P i)]
    {B : ∀ i,Disks 4 Unit (P i)} {φ : Fin k → Rim ≃ₜ Rim} {A : Disks 4 (Fin k) Z}
    (F : ClosedSum X A B φ) (r : C(X,Z)) : Prop :=
  (∀ x,r (F.base x) = x.val) ∧ (∀ i,∃ d : C((B i).remains,Disk), ∀ y,r (F.limb i y) = A.e i (d y))

theorem star_step {P : Fin (k+1) → Type} [∀ i,TopologicalSpace (P i)]
    {B : ∀ i,Disks 4 Unit (P i)} {φ : Fin (k+1) → Rim ≃ₜ Rim} {A : Disks 4 (Fin k) Z}
    {F : Old X A B φ} {D : Disks 4 Unit X} {C : New A} {m : X ≃ₜ X}
    (al : Aligned F m D C) (G : Step Y D (B 0) (φ 0))
    {q : C(X,Z)} {r : C(Y,X)} (prev : StarPinch F q) (pin : Pinches G r) :
    StarPinch (al.join G) (q.comp ((⟨m.symm,m.symm.continuous⟩ : C(X,X)).comp r)) := by
  have old (x : D.remains) : m.symm (r (G.base x)) = m.symm x.val := congrArg m.symm (pin.1 x)
  constructor
  · intro x
    change q (m.symm (r (G.base (al.toBase x)))) = _
    rw [old]
    change q (m.symm (m (F.base (C.retain x)))) = _
    rw [m.symm_apply_apply]
    exact prev.1 _
  · intro i
    cases i using Fin.cases with
    | zero =>
      obtain ⟨d,hd⟩ := pin.2
      refine ⟨d,fun y => ?_⟩
      change q (m.symm (r (G.limb () y))) = C.disk (d y)
      rw [hd,← al (d y),m.symm_apply_apply]
      exact prev.1 _
    | succ i =>
      obtain ⟨d,hd⟩ := prev.2 i
      refine ⟨d,fun y => ?_⟩
      change q (m.symm (r (G.base (al.toLimb i y)))) = A.e i (d y)
      rw [old]
      change q (m.symm (m (F.limb i y))) = _
      rw [m.symm_apply_apply,hd]

variable [ChartedSpace (Euc 4) Z] {W : Type} [TopologicalSpace W] [ChartedSpace (Euc 4) W]
    {P : Fin k → Type} [∀ i,TopologicalSpace (P i)] {B : ∀ i,Disks 4 Unit (P i)}
    {φ : Fin k → Rim ≃ₜ Rim} {ι : Type} {S : ι → Type} [∀ i,TopologicalSpace (S i)]
    [∀ i,ChartedSpace (Euc 2) (S i)] [∀ i,IsManifold (𝓡 2) ∞ (S i)]
    [CompactSpace Z] [T2Space Z] [ConnectedSpace Z] [Finite ι] [∀ i,T2Space (S i)]
    [∀ i,SecondCountableTopology (S i)] [∀ i,CompactSpace (S i)]
    {K : Set Z} {a : ∀ i,S i → Z} {g : ∀ i,S i → W}

theorem protect (H : History Z k P B φ W) {c : C(W,Z)} (hc : H.Retracts c)
    (ad : H.Admits a g) (cl : IsClosed K) (ne : K.Nonempty) (proper : K ≠ univ)
    (incl : ∀ i y, a i y ∈ K) :
    ∃ (A : Disks 4 (Fin k) Z) (F : ClosedSum W A B φ) (p : Z → W) (d : C(W,Z)),
      Nonempty (Extension A) ∧ Safe F K p ∧ (∀ i y, p (a i y) = g i y) ∧
      StarPinch F d ∧ c.Homotopic d := by
  induction H with
  | refl =>
    change c = ContinuousMap.id Z at hc
    change g = a at ad
    subst c g
    exact ⟨empty Z,initial Z _ _,id,ContinuousMap.id _,⟨emptyExtension Z⟩,
      fun z _ => ⟨fun n => Fin.elim0 n,⟨empty_all _,rfl⟩,
        (Diffeomorph.refl (𝓡 4) Z ∞).isLocalDiffeomorph z⟩,fun _ _ => rfl,
      ⟨fun _ => rfl,fun i => Fin.elim0 i⟩,.refl _⟩
  | @attach k P tp B φ X Y tx ty cx cy mx hx sc con o prev b pos D disk G j agrees smooth ih =>
    obtain ⟨q,r,hq,hr,rfl⟩ := hc
    obtain ⟨s,es,ad,ds,next⟩ := ad
    obtain ⟨A,F,p,d,⟨E⟩,safe,fixed,old,h⟩ := ih hq ad
    obtain ⟨U,op,sub,⟨x,hx⟩,clear⟩ := fresh_room (B:=B) (φ:=φ) F cl ne proper
      (fun z hz => (safe z hz).1)
    obtain ⟨C,m,al,ext,small,hom,fix⟩ := align_with_homotopy (𝓡 4) o s es b pos ds
      (B:=B) (φ:=φ) F E U op sub ⟨⟨x,BoundarylessManifold.isInteriorPoint⟩,hx⟩ disk
    have clean (x) : C.disk x ∉ K := clear (C.asOld x) (small x)
    have ok := advance (B:=B) (φ:=φ) safe m C al clean G j agrees smooth
    have eq (i) (y) : (j ∘ m ∘ p) (a i y) = g i y := by
      obtain ⟨h,nx⟩ := next i y
      have e : m (s i y).val = (s i y).val := fix i y
      change j (m (p (a i y))) = _
      rw [fixed,e]
      exact (agrees ⟨_,h⟩).trans nx
    exact ⟨C.more,al.join G,j ∘ m ∘ p,_,ext,ok,eq,star_step al G old hr,
      h.comp (hom.comp (.refl r))⟩

end SurfaceConcordance.Sum.Glue.Six.History
