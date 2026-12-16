module

public import Brunnian.Collar.BoundaryTrace

/-!
# Homotopy extension with prescribed boundary values

At time t, the interval of collar heights is stretched to [-t,1].
This fixes the far edge, so the continuous maps agree there exactly.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function ContinuousMap KnotUnits

theorem standard_boundary_hep (a : SmoothCollars) : BoundaryHEP := by
  classical
  intro D A B i m hi ca F b h
  obtain ⟨d⟩ := a A
  obtain ⟨K,ck,pos,neg⟩ := d.boundary_trace i m hi ca F b h
  let Z := unitInterval × A.pts
  let x (z : Z) := z.2.val
  let t (z : Z) := z.1.val
  let y (z : Z) := ((1 + t z) * d.ht (x z) - t z, d.foot (x z))
  let W := x ⁻¹' d.strip
  have cx : Continuous x := continuous_subtype_val.comp continuous_snd
  have ct : Continuous t := continuous_subtype_val.comp continuous_fst
  have y₀ (z : Z) (hz : z ∈ W) : y z ∈ SmoothCollar.extended A := by
    have u : d.ht (x z) ∈ Times := (d.coords hz).1
    have v : t z ∈ Times := z.1.property
    refine ⟨⟨?_,?_⟩,(d.coords hz).2⟩
    · change -1 ≤ (1 + t z) * d.ht (x z) - t z
      linarith [v.2, mul_nonneg (by linarith [v.1] : 0 ≤ 1 + t z) u.1]
    · change (1 + t z) * d.ht (x z) - t z ≤ 1
      linarith [mul_le_mul_of_nonneg_left u.2 (by linarith [v.1] : 0 ≤ 1 + t z)]
  have cy : ContinuousOn y W := by
    have q : MapsTo x W d.strip := fun _ hz => hz
    have e := d.smooth_ht.continuousOn.comp cx.continuousOn q
    exact ((((continuousOn_const.add ct.continuousOn).mul e).sub ct.continuousOn)).prodMk
      (d.smooth_foot.continuousOn.comp cx.continuousOn q)
  let f (z : Z) := if z ∈ W then K (y z) else F z.2
  have base (z : Z) (hz : z ∈ W) (e : y z = d.k (x z)) : f z = F z.2 := by
    unfold f
    rw [ite_eq_left hz,e]
    exact pos _ _ (d.coords hz) (d.right hz)
  have cf : Continuous f := by
    obtain ⟨U,hu,e⟩ := d.opened
    obtain ⟨Q,hq,l⟩ := d.closed
    have w : IsClosed W := by
      have eq : W = x ⁻¹' Q := by
        ext z
        exact ⟨fun hz => (l.le hz).2,fun hz => l.ge ⟨z.2.property,hz⟩⟩
      rw [eq]
      exact hq.preimage cx
    have c₁ : ContinuousOn f W :=
      (ck.comp cy (fun z => y₀ z)).congr (fun _ hz => ite_eq_left hz)
    have c₂ : ContinuousOn f (x ⁻¹' Uᶜ) := by
      refine (F.continuous.comp continuous_snd).continuousOn.congr ?_
      intro z hz
      by_cases h : z ∈ W
      · have v : d.ht (x z) ∈ Times := (d.coords h).1
        have r : d.ht (x z) = 1 := v.2.eq_or_lt.resolve_right fun g =>
          hz (e.le ⟨_,⟨⟨v.1,g⟩,(d.coords h).2⟩,d.right h⟩).2
        apply base z h
        apply Prod.ext
        · change (1 + t z) * d.ht (x z) - t z = d.ht (x z)
          rw [r]
          ring
        rfl
      exact ite_eq_right h
    have cov : W ∪ x ⁻¹' Uᶜ = univ := by
      apply eq_univ_of_forall
      intro z
      by_cases u : x z ∈ U
      · obtain ⟨q,hq',a'⟩ := e.ge ⟨z.2.property,u⟩
        exact Or.inl ⟨q,⟨⟨hq'.1.1,hq'.1.2.le⟩,hq'.2⟩,a'⟩
      exact Or.inr u
    rw [← continuousOn_univ,← cov]
    exact c₁.union_of_isClosed c₂ w (hu.isClosed_compl.preimage cx)
  let G : C(A.pts,B.pts) := ⟨fun z => f (1,z),cf.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨G,⟨⟨⟨f,cf⟩,?_,fun _ => rfl⟩⟩,?_⟩
  · intro z
    change f (0,z) = F z
    by_cases hz : (0,z) ∈ W
    · apply base _ hz
      simp [y,t,SmoothCollar.ht,SmoothCollar.foot]
    exact ite_eq_right hz
  · apply ContinuousMap.ext
    intro z
    let u := i.emb.map z
    have e : u.val = z.val := by change i.f _ = _; rw [hi]; rfl
    have hz := m.le z.property
    have hw : ((1:unitInterval),u) ∈ W := by
      change u.val ∈ d.strip
      rw [e]
      exact d.face hz
    change f (1,u) = _
    simp only [f,ite_eq_left hw,y,t,x,e,SmoothCollar.ht,SmoothCollar.foot,d.on_face hz]
    simpa using neg z

end Brunnian
