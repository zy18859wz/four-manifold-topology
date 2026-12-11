import SurfaceConcordance.MoveAnnulus

/-! Construct the required chart in an arbitrary prescribed open
neighbourhood of the band. The rest of the surface is excluded by compactness. -/
noncomputable section
namespace SurfaceConcordance.Band
open Geometric Filter Topology Set
open scoped Manifold ContDiff Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {f : C(S,X)}


theorem Scale.segment (u : Scale) (one : u 1 = 1) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    u t ∈ Icc (0:ℝ) 1 := by
  constructor
  · by_contra! e
    obtain ⟨y,hy,h⟩ := intermediate_value_Icc ht.2 u.smooth.continuous.continuousOn
      (show (0:ℝ) ∈ Icc (u t) (u 1) from ⟨e.le,one.symm ▸ zero_le_one⟩)
    have a : y = 0 := u.inj (h.trans u.zero.symm)
    have d := le_antisymm (a ▸ hy.1 : t ≤ 0) ht.1
    rw [d,u.zero] at e; exact lt_irrefl _ e
  · by_contra! e
    obtain ⟨y,hy,h⟩ := intermediate_value_Icc ht.1 u.smooth.continuous.continuousOn
      (show (1:ℝ) ∈ Icc (u 0) (u t) from ⟨u.zero.symm ▸ zero_le_one,e.le⟩)
    have a : y = 1 := u.inj (h.trans one.symm)
    have d := le_antisymm ht.2 (a ▸ hy.2 : 1 ≤ t)
    rw [d,one] at e; exact lt_irrefl _ e

variable {M : Type*} [TopologicalSpace M]
def trace (e : C(M × ℝ,X)) (f : C(S,X)) : Set M := {m | e (m,0) ∈ range f}
def locus (e : C(M × ℝ,X)) (b : Cylinder → M) : Set X :=
  (fun m => e (m,0)) '' (b '' strip)

/-- The original surface lies in the central three-manifold on a
neighbourhood of its intersection with the band. -/
def NearMiddle (e : C(M × ℝ,X)) (f : C(S,X)) (b : Cylinder → M) : Prop :=
  ∃ A : Set S, IsOpen A ∧ f ⁻¹' locus e b ⊆ A ∧ ∀ z ∈ A, ∃ m, f z = e (m,0)

variable [ChartedSpace (Euc 3) M] [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
    [T2Space S] [T2Space X] [CompactSpace S] [T2Space M] [SecondCountableTopology M]
    [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X] [IsManifold (𝓡 3) ∞ M]
    {e : C(M × ℝ,X)} {b : Cylinder → M} {O : Set X}

/-- The marking of the narrow chart includes the actual given boundary,
radial segments and core, with an odd reparametrization of the radius. -/
structure Adapted (B : Patch f) (e : C(M × ℝ,X)) (b : Cylinder → M) (O : Set X) : Prop where
  smooth : B.Smooth
  small : ∀ z, B.P z ∈ O
  radial : ∃ u : Scale, u 1 = 1 ∧ ∀ (x : UnitAddCircle) t, t ∈ Icc (0:ℝ) 1 →
    B.P (x,0,t,0) = e (b (x,u t),0)

theorem NeatBand.adapt (h : NeatBand b (trace e f)) (o : OrientedAtlas 3 M)
    (d : Product e) (near : NearMiddle e f b)
    (ef : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f)
    (op : IsOpen O) (sub : locus e b ⊆ O) :
    ∃ B : Patch f, Adapted B e b O := by
  obtain ⟨A,oa,ca,am⟩ := near
  let V := O ∩ (f '' Aᶜ)ᶜ
  have ov : IsOpen V := op.inter
    (oa.isClosed_compl.isCompact.image f.continuous).isClosed.isOpen_compl
  have inside : (b '' strip) ×ˢ {(0:ℝ)} ⊆ e ⁻¹' V := by
    rintro ⟨m,t⟩ ⟨hm,ht⟩
    have e0 : t = 0 := ht
    subst t
    have a : e (m,0) ∈ locus e b := ⟨m,hm,rfl⟩
    refine ⟨sub a,?_⟩
    rintro ⟨z,hz,eq⟩
    exact hz (ca (show f z ∈ locus e b from eq.symm ▸ a))
  obtain ⟨U,R,ou,or',ku,zr,prod⟩ := generalized_tube_lemma
    (strip_compact.image_of_continuousOn h.cont) isCompact_singleton
      (ov.preimage e.continuous) inside
  obtain ⟨v,vr⟩ := Scale.transverse (or'.mem_nhds (zr (mem_singleton _)))
  have ct : IsClosed (trace e f) := (isCompact_range f.continuous).isClosed.preimage
    (e.continuous.comp (continuous_id.prodMk continuous_const))
  obtain ⟨N⟩ := h.normal o ct ou (fun y hy => ku (mem_image_of_mem _ hy))
  have small (z : Chart) : N.space e v z ∈ V :=
    prod ⟨N.small z.1 z.2.2.1 z.2.1,vr z.2.2.2⟩
  have pairs (z w : Chart) : N.space e v z = N.space e v w ↔ w = z ∨ w = deck z := by
    rcases z with ⟨x,s,t,r⟩
    rcases w with ⟨y,a,u,c⟩
    simp only [Normal.space,d.op.injective.eq_iff,Prod.mk.injEq,N.fib,v.inj.eq_iff,deck]
    aesop
  have hit (z : Chart) : N.space e v z ∈ range f ↔
      z.2.2.2 = 0 ∧ (z.2.2.1 = -1 ∨ z.2.2.1 = 1) := by
    rcases z with ⟨x,s,u,r⟩
    constructor
    · rintro ⟨y,eq⟩
      have ay : y ∈ A := by
        by_contra hy
        exact (small (x,s,u,r)).2 ⟨y,hy,eq⟩
      obtain ⟨m,hm⟩ := am _ ay
      have aux : (N.N ((x,N.u u),s),v r) = (m,0) := d.op.injective (eq.symm.trans hm)
      have tr : N.N ((x,N.u u),s) ∈ trace e f := by
        rw [show N.N ((x,N.u u),s) = m from congrArg Prod.fst aux]
        exact ⟨y,hm⟩
      exact ⟨v.inj ((congrArg Prod.snd aux).trans v.zero.symm),(N.seam x u s).mp tr⟩
    · rintro ⟨h0,hu⟩
      change r = 0 at h0
      subst r
      simp only [Normal.space,v.zero]
      exact (N.seam x u s).mpr hu
  obtain ⟨B,sm,eq⟩ := from_overlap ef _ (N.assemble e v d) pairs hit
  refine ⟨B,sm,fun z => ?_,N.u,N.one,?_⟩
  · rw [show B.P z = _ from congrFun eq z]; exact (small _).1
  intro x t ht
  have bel : (x,N.u t) ∈ strip :=
    ⟨mem_univ _,le_trans (by norm_num) (N.u.segment N.one _ ht).1,(N.u.segment N.one _ ht).2⟩
  rw [show B.P _ = _ from congrFun eq (x,0,t,0),Normal.space]
  exact congrArg e (Prod.ext (N.middle _ _ bel) v.zero)

end SurfaceConcordance.Band

