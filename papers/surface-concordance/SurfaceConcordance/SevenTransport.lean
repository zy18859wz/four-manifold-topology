import SurfaceConcordance.SevenSafe

/-! Reassociate the same sequence of sums as in Section 6 while retaining
a smooth copy of any prescribed proper compact subset of the initial
ambient. The subset need not avoid the original attaching balls. -/
noncomputable section
namespace SurfaceConcordance.Sum.Glue.Six
open Geometric Set Topology SmoothInterior Manifold
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u

variable {ι : Type*} {S : ι → Type*} [∀ i,TopologicalSpace (S i)]
    [∀ i,ChartedSpace (Euc 2) (S i)] [∀ i,IsManifold (𝓡 2) ∞ (S i)]
    {Z : Type u} [TopologicalSpace Z] [ChartedSpace (Euc 4) Z] (a : ∀ i,S i → Z)


variable {k : ℕ} {W : Type u} [TopologicalSpace W] [ChartedSpace (Euc 4) W]
    {P : Fin k → Type u} [∀ i,TopologicalSpace (P i)]
    {B : ∀ i, Disks 4 Unit (P i)} {φ : Fin k → Rim ≃ₜ Rim} {g : ∀ i,S i → W}

variable [CompactSpace Z] [T2Space Z] [ConnectedSpace Z] [Finite ι] [∀ i,T2Space (S i)]
    [∀ i,SecondCountableTopology (S i)] [∀ i,CompactSpace (S i)]
    {K : Set Z}

theorem SmoothSequence.protect (seq : SmoothSequence a k P B φ W g)
    (cl : IsClosed K) (ne : K.Nonempty) (proper : K ≠ univ)
    (incl : ∀ i y, a i y ∈ K) :
    ∃ (A : Disks 4 (Fin k) Z) (F : ClosedSum W A B φ) (p : Z → W),
      Nonempty (Extension A) ∧ Protects a F g ∧ Safe F K p ∧ ∀ i y, p (a i y) = g i y := by
  induction seq with
  | refl =>
    exact ⟨empty Z,initial Z _ _,id,⟨emptyExtension Z⟩,
      fun i y => ⟨fun n => Fin.elim0 n,empty_all _,rfl⟩,
      fun z _ => ⟨fun n => Fin.elim0 n,⟨empty_all _,rfl⟩,
        (Diffeomorph.refl (𝓡 4) Z ∞).isLocalDiffeomorph z⟩,fun _ _ => rfl⟩
  | @attach k P tp B φ W Y tw ty cw cy mw hw sw conn o s es prev b pos ds D disk G j agrees smooth g next ih =>
    obtain ⟨A,F,p,⟨E⟩,_,safe,fixed⟩ := ih
    obtain ⟨U,op,sub,⟨x,hx⟩,clear⟩ := fresh_room (B:=B) (φ:=φ) F cl ne proper
      (fun z hz => (safe z hz).1)
    obtain ⟨C,m,al,ext,small,fix⟩ := align_inside (𝓡 4) o s es b pos ds
      (B:=B) (φ:=φ) F E U op sub ⟨⟨x,BoundarylessManifold.isInteriorPoint⟩,hx⟩ disk
    have clean (x) : C.disk x ∉ K := clear (C.asOld x) (small x)
    have ok := advance (B:=B) (φ:=φ) safe m C al clean G j agrees smooth
    have eq (i) (y) : (j ∘ m ∘ p) (a i y) = g i y := by
      obtain ⟨h,nx⟩ := next i y
      have e : m (s i y).val = (s i y).val := fix i y
      change j (m (p (a i y))) = _
      rw [fixed,e]
      exact (agrees ⟨_,h⟩).trans nx
    refine ⟨C.more,al.join G,j ∘ m ∘ p,ext,?_,ok,eq⟩
    intro i y
    obtain ⟨off,⟨h,e⟩,_⟩ := ok _ (incl i y)
    exact ⟨off,h,e.trans (eq i y)⟩

theorem SmoothSequence.carry (seq : SmoothSequence a k P B φ W g)
    (cl : IsClosed K) (ne : K.Nonempty) (proper : K ≠ univ)
    (incl : ∀ i y, a i y ∈ K) :
    ∃ p : Z → W, InjOn p K ∧ (∀ z ∈ K, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ p z) ∧
      ∀ i y, p (a i y) = g i y := by
  obtain ⟨A,F,p,_,_,safe,fixed⟩ := seq.protect a cl ne proper incl
  refine ⟨p,?_,fun z hz => (safe z hz).2.2,fixed⟩
  intro x hx y hy e
  obtain ⟨_,⟨h,ex⟩,_⟩ := safe x hx
  obtain ⟨_,⟨h',ey⟩,_⟩ := safe y hy
  exact congrArg Subtype.val (F.left.injective (ex.trans (e.trans ey.symm)))

end SurfaceConcordance.Sum.Glue.Six
