module

public import Formal.Compression
public import Formal.LocalSmooth

@[expose] public section
noncomputable section
open Set ContDiff
open scoped Classical

namespace Niu

/-- Smooth families give paths of actual representatives. The auxiliary function
outside the parameter interval may be chosen arbitrarily. -/
theorem promote_path {p : ℝ → ↥Rel} (hp : SmoothPath (fun t => preferred (p t))) :
    ∃ h : ℝ → RS, (∀ t ∈ Icc (0:ℝ) 1, (h t).val = p t) ∧ SmJoint h := by
  let h : ℝ → RS := fun t => if ht : t ∈ Icc (0:ℝ) 1 then ⟨p t,hp.slice ht⟩ else 1
  have he (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : (h t).val = p t := by
    simp only [h,dite_eq_left ht]
  obtain ⟨r,hr,k⟩ := hp.collar
  refine ⟨h, he, hp.sm.congr ?_, hp.inv.congr ?_, r, hr, ?_⟩
  · intro x hx
    exact congrArg (fun f => preferred f x.2) (he x.1 hx.1)
  · intro x hx
    exact congrArg (fun f => (preferred f).symm x.2) (he x.1 hx.1)
  · intro t ht z hz
    exact (congrArg (fun f => preferred f z) (he t ht)).trans (k t ht z hz)

/-- Smoothness of the affine conjugation, with a moving center and positive
radius. Unlike a topological seam argument, this uses the ambient smooth lift. -/
theorem compress_contDiffOn (f : ↥Rel) (hf : ContDiff ℝ ∞ (preferred f))
    (b : ℝ → Euc3) (s : ℝ → ℝ) (hb : ContDiff ℝ ∞ b) (hs : ContDiff ℝ ∞ s)
    (hr : ∀ t ∈ Icc (0:ℝ) 1, 0 < s t) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Strip =>
      let w := preferred f (p.2.1,(s p.1)⁻¹ • (p.2.2-b p.1))
      (w.1,b p.1 + s p.1 • w.2)) (Icc 0 1 ×ˢ univ) := by
  let D : Set (ℝ × Strip) := Icc 0 1 ×ˢ univ
  have hc : ContDiffOn ℝ ∞ (fun p : ℝ × Strip => b p.1) D :=
    (hb.comp contDiff_fst).contDiffOn
  have hd : ContDiffOn ℝ ∞ (fun p : ℝ × Strip => s p.1) D :=
    (hs.comp contDiff_fst).contDiffOn
  have hi := hd.inv (fun p hp => (hr p.1 hp.1).ne')
  have hm : ContDiffOn ℝ ∞ (fun p : ℝ × Strip =>
      preferred f (p.2.1,(s p.1)⁻¹ • (p.2.2-b p.1))) D :=
    hf.comp_contDiffOn (contDiff_snd.contDiffOn.fst.prodMk
      (hi.smul (contDiff_snd.contDiffOn.snd.sub hc)))
  exact hm.fst.prodMk (hc.add (hd.smul hm.snd))

set_option maxHeartbeats 600000 in
theorem smooth_compress (f : RS) (a : Euc3) (r : ℝ) (hr : 0 < r) (ha : ‖a‖ + r ≤ 1) :
    ∃ g : RS, g.val = compress f.val a r hr ha ∧ qD g = qD f := by
  let b : ℝ → Euc3 := fun t => t • a
  let s : ℝ → ℝ := fun t => 1-t+t*r
  have hs (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0 < s t := by
    unfold s
    rcases eq_or_lt_of_le ht.1 with he|hl
    · rw [← he]; norm_num
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht.2) (mul_pos hl hr)
  have hb (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖b t‖ + s t ≤ 1 := by
    unfold b s
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    nlinarith [mul_le_mul_of_nonneg_left ha ht.1]
  let p : ℝ → ↥Rel := fun t => if ht : t ∈ Icc (0:ℝ) 1 then
      compress f.val (b t) (s t) (hs t ht) (hb t ht) else f.val
  have he (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      p t = compress f.val (b t) (s t) (hs t ht) (hb t ht) := by
    simp only [p,dite_eq_left ht]
  have hc : ContDiff ℝ ∞ b := by unfold b; fun_prop
  have hd : ContDiff ℝ ∞ s := by unfold s; fun_prop
  have hsm : SmoothPath (fun t => preferred (p t)) := by
    refine ⟨(compress_contDiffOn f.val f.property.sm b s hc hd hs).congr ?_,
      (compress_contDiffOn f.val⁻¹ (by rw [map_inv]; exact f.property.inv) b s hc hd hs).congr ?_, ?_⟩
    · intro x hx
      rw [he _ hx.1,preferred_compress]
    · intro x hx
      rw [he _ hx.1,← Homeomorph.inv_def,← map_inv,compress_inv,preferred_compress]
    · obtain ⟨c,hc',hfix⟩ := f.property.collar
      let m : ℝ := max c (‖a‖ + r*c)
      have hm : m < 1 := max_lt hc' (by nlinarith)
      refine ⟨m,hm,?_⟩
      intro t ht z hz
      have hest : ‖b t‖ + s t*c ≤ m := by
        have hl : c ≤ m := le_max_left _ _
        have hu : ‖a‖ + r*c ≤ m := le_max_right _ _
        unfold b s
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
        linarith [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr ht.2),
          mul_le_mul_of_nonneg_left hu ht.1]
      have hdist : c ≤ ‖(s t)⁻¹ • (z.2-b t)‖ := by
        rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos (hs t ht),inv_mul_eq_div,
          le_div_iff₀ (hs t ht)]
        have hu := norm_add_le (z.2-b t) (b t)
        rw [sub_add_cancel] at hu
        linarith
      rw [he _ ht,compress,StripDescent.preferred_rel]
      change radial (b t) (s t) (hs t ht)
        (preferred f.val ((radial (b t) (s t) (hs t ht)).symm z)) = z
      rw [hfix ((radial (b t) (s t) (hs t ht)).symm z) hdist,Homeomorph.apply_symm_apply]
  obtain ⟨h,hp,hj⟩ := promote_path hsm
  have h0 : h 0 = f := by
    apply Subtype.ext
    rw [hp _ (left_mem_Icc.mpr zero_le_one), he _ (left_mem_Icc.mpr zero_le_one)]
    simp [b,s,compress_id]
  have h1 : (h 1).val = compress f.val a r hr ha := by
    rw [hp _ (right_mem_Icc.mpr zero_le_one), he _ (right_mem_Icc.mpr zero_le_one)]
    simp [b,s]
  exact ⟨h 1,h1,(qD_eq_iff.mpr ⟨h,h0,rfl,hj⟩).symm⟩

/-- Smooth representatives in disjoint closed product tubes. -/
theorem exists_disjoint_smooth (f g : RS) :
    ∃ F G : RS, qD F = qD f ∧ qD G = qD g ∧ Commute F G ∧
    ∃ x y : Euc3, ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ‖x‖ + a ≤ 1 ∧ ‖y‖ + b ≤ 1 ∧
      Disjoint (Metric.closedBall x a) (Metric.closedBall y b) ∧
      (∀ v : V, a ≤ ‖v.2.val - x‖ → F.val.val v = v) ∧
      (∀ v : V, b ≤ ‖v.2.val - y‖ → G.val.val v = v) := by
  obtain ⟨x,y,a,b,ha,hb,hx,hy,hd,h⟩ := exists_disjoint_compress f.val g.val
  obtain ⟨F,hF,hf⟩ := smooth_compress f x a ha hx
  obtain ⟨G,hG,hg⟩ := smooth_compress g y b hb hy
  refine ⟨F,G,hf,hg,?_,x,y,a,b,ha,hb,hx,hy,hd,?_,?_⟩
  · show F * G = G * F
    apply Subtype.ext
    change F.val * G.val = G.val * F.val
    rw [hF,hG,h.eq]
  · rw [hF]
    exact compress_fixed _ _ _ _ _
  · rw [hG]
    exact compress_fixed _ _ _ _ _

theorem DSS_comm (u v : DSS) : u*v = v*u := by
  obtain ⟨f,rfl⟩ := qD_surjective u
  obtain ⟨g,rfl⟩ := qD_surjective v
  obtain ⟨F,G,hf,hg,hfg,_⟩ := exists_disjoint_smooth f g
  rw [← hf,← hg,← map_mul,← map_mul,hfg.eq]

instance smoothTubeCommutative : CommGroup DSS where
  mul_comm := DSS_comm

end Niu
