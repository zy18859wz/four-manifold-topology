module

public import Brunnian.Germs.Coordinates

/-!
# Ambient motions realizing adapted changes of germs

Shrink to a single coordinate ball. The family of embeddings has
constant trace on the knot, so supported isotopy extension for a
marked submanifold gives a smooth ambient motion preserving the knot
throughout. Two such motions can be compared or reversed.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Germs
open Set Function Filter Topology KnotUnits
open scoped ContDiff

variable {X : Four} {K : Tubed X} {b : V → V} {u v w : Space → V}

def Preserves (K : Tubed X) (H : Motion true X.pts ∅) : Prop :=
  ∀ t ∈ Times, (fun x => (H.F (t,x)).2) '' K.knot = K.knot

theorem Preserves.comp {H G : Motion true X.pts ∅} (a : Preserves K H) (c : Preserves K G) :
    Preserves K (H.comp G) := by
  intro t ht
  let f := fun x => (H.F (t,x)).2
  let g := fun x => (G.F (t,x)).2
  have e : EqOn (fun x => ((H.comp G).F (t,x)).2) (f ∘ g) K.knot := by
    intro x hx
    have d : G.F (t,x) = (t,g x) :=
      Prod.ext (G.forward.level _ ⟨ht,K.knot_subset hx⟩) rfl
    change (H.F (G.F (t,x))).2 = _
    rw [d]
    rfl
  rw [image_congr e,image_comp,show g '' K.knot = K.knot from c t ht]
  exact a t ht

theorem Preserves.symm {H : Motion true X.pts ∅} (a : Preserves K H) :
    Preserves K (H.symm (empty_subset _)) := by
  intro t ht
  let f := fun x => (H.F (t,x)).2
  let g := fun x => (H.G (t,x)).2
  have l : LeftInvOn g f X.pts := by
    intro x hx
    have d : H.F (t,x) = (t,f x) := Prod.ext (H.forward.level _ ⟨ht,hx⟩) rfl
    have e := H.left (show (t,x) ∈ TrackSpace X.pts from ⟨ht,hx⟩)
    rw [d] at e
    exact congrArg Prod.snd e
  exact PairMotion.inverse_core l (a t ht)

/-- Equivalence of germs under a smooth ambient motion of the pair. -/
def Related (K : Tubed X) (u v : Space → V) : Prop :=
  ∃ H : Motion true X.pts ∅, Preserves K H ∧
    ∀ᶠ x in 𝓝 (0 : Space), u x ∈ X.pts ∧ H.last (u x) = v x

theorem Related.symm (p : Related K u v) : Related K v u := by
  obtain ⟨H,h,e⟩ := p
  refine ⟨H.symm (empty_subset _),h.symm,?_⟩
  filter_upwards [e] with x hx
  rw [← hx.2]
  exact ⟨H.maps hx.1,H.left_last (empty_subset _) hx.1⟩

theorem Related.trans (p : Related K u v) (q : Related K v w) : Related K u w := by
  obtain ⟨H,h,e⟩ := p
  obtain ⟨G,g,d⟩ := q
  refine ⟨G.comp H,g.comp h,?_⟩
  filter_upwards [e,d] with x hx dx
  refine ⟨hx.1,?_⟩
  rw [G.comp_last H hx.1,comp_apply,hx.2,dx.2]

def chart (b : V → V) (f : Space → Space) := b ∘ write ∘ f

theorem Family.ambient {F : ℝ × Space → Space} {U : Set Space}
    (p : Family F U) (s : SupportedMarkedIsotopyExtension) (cx : X.Closed)
    (e : IsEmb b (disk 4) X.pts) (k : CutsDisk K b) :
    Related K (chart b (fun x => F (0,x))) (chart b (fun x => F (1,x))) := by
  obtain ⟨T,ot,zt,j⟩ := small_disk
  obtain ⟨A,ha,a⟩ := p.small ot zt
  obtain ⟨B,hb,sub,d⟩ := p.inverse
  obtain ⟨c,hc,hl,r⟩ := scale_exists (inter_mem ha hb)
  let v := fun z : ℝ × V => (z.1,scaled c z.2)
  let M := write ∘ F ∘ v
  have m (t : ℝ) (ht : t ∈ Times) : IsEmb (fun x => M (t,x)) (disk 4) (disk 4) := by
    obtain ⟨g,l,w⟩ := (d t ht).1
    have fs : SmoothOn (fun x => F (t,x)) B := by
      have smooth : SmoothOn F (univ ×ˢ U) :=
        fun _ h => ⟨univ ×ˢ U,isOpen_univ.prod p.op,h,F,p.smooth,fun _ _ => rfl⟩
      exact smooth.comp (.of_contDiff (contDiff_const.prodMk contDiff_id))
        (fun _ h => ⟨trivial,sub h⟩)
    exact scaled_emb hc hl (fs.mono (inter_subset_right (s := A))) (fun _ h => l h.2)
      (w.mono (image_mono inter_subset_right)) r
      (fun _ h => j (a t ht h.1))
  have vs : SmoothOn v (TrackSpace (disk 4)) :=
    .of_contDiff (contDiff_fst.prodMk ((scaled_smooth c).comp contDiff_snd))
  have fs : SmoothOn F (univ ×ˢ U) :=
    fun _ h => ⟨univ ×ˢ U,isOpen_univ.prod p.op,h,F,p.smooth,fun _ _ => rfl⟩
  have ms : SmoothOn M (TrackSpace (disk 4)) :=
    (SmoothOn.of_contDiff write_smooth).comp
      (fs.comp vs (fun z hz => ⟨trivial,sub (r hz.2).2⟩)) (mapsTo_univ _ _)
  have sm := e.smooth.comp ms (fun z hz => (m z.1 hz.1).maps hz.2)
  have cut (t : ℝ) (ht : t ∈ Times) (x : V) (hx : x ∈ disk 4) :
      (b ∘ M) (t,x) ∈ K.knot ↔ x 0 = 0 ∧ x 1 = 0 := by
    rw [comp_apply,k _ ((m t ht).maps hx)]
    change ((F (t,scaled c x)).1.1 = 0 ∧ (F (t,scaled c x)).1.2 = 0) ↔ _
    exact (Prod.ext_iff.symm.trans ((d t ht).2 _ (r hx).2)).trans (scaled_zero_iff hc x)
  obtain ⟨H,z,h⟩ := Pairs.ball_isotopy s cx K.smooth_core sm
    (fun t ht => e.comp (m t ht)) cut
  refine ⟨H,h,?_⟩
  have near : ∀ᶠ x : Space in 𝓝 0, c⁻¹ • x ∈ T := by
    have sc : Continuous (fun x : Space => c⁻¹ • x) := by fun_prop
    exact sc.continuousAt.eventually (ot.eventually_mem (by simp [zt]))
  filter_upwards [near] with x hx
  let y := write (c⁻¹ • x)
  have hy := j hx
  have eq : scaled c y = x := by
    have h₀ : read (c • y) = c • read y := rfl
    rw [scaled,h₀,show read y = c⁻¹ • x from rfl,smul_inv_smul₀ hc.ne']
  have lands := (m 0 (left_mem_Icc.mpr zero_le_one)).maps hy
  have hlast : H.last (b (M (0,y))) = b (M (1,y)) :=
    congrArg Prod.snd (z 1 (right_mem_Icc.mpr zero_le_one) y hy)
  change write (F (0,scaled c y)) ∈ disk 4 at lands
  change H.last (b (write (F (0,scaled c y)))) = b (write (F (1,scaled c y))) at hlast
  rw [eq] at lands hlast
  exact ⟨e.maps lands,hlast⟩

end Brunnian.Germs
