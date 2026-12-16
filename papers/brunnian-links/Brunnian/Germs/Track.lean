module

public import Brunnian.Germs.Blocks

/-!
# Tracks of germs preserving a coordinate plane

Local invertibility of the map keeping the last two input coordinates
and taking the first two output coordinates prevents extra intersections
with the plane. Apply the inverse function theorem to the full map as
well to keep the parametrizations embedded.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Germs
open Set Function Filter Topology
open scoped ContDiff

structure Family (F : ℝ × Space → Space) (U : Set Space) : Prop where
  op : IsOpen U
  origin : (0 : Space) ∈ U
  smooth : ContDiffOn ℝ ∞ F (univ ×ˢ U)
  center : ∀ t ∈ Times, F (t,0) = 0
  plane : ∀ t ∈ Times, ∀ x ∈ U, x.1 = 0 → (F (t,x)).1 = 0
  positive : ∀ t ∈ Times, Positive (fderiv ℝ (fun x => F (t,x)) 0)

variable {F : ℝ × Space → Space} {U : Set Space}

theorem Family.inverse (p : Family F U) :
    ∃ W ∈ 𝓝 (0 : Space), W ⊆ U ∧ ∀ t ∈ Times,
      (∃ g : Space → Space, LeftInvOn g (fun x => F (t,x)) W ∧
        SmoothOn g ((fun x => F (t,x)) '' W)) ∧
      ∀ x ∈ W, (F (t,x)).1 = 0 ↔ x.1 = 0 := by
  let G := fun z : ℝ × Space => ((F z).1,z.2.2)
  have gs : ContDiffOn ℝ ∞ G (univ ×ˢ U) := p.smooth.fst.prodMk contDiffOn_snd.snd
  have gi (t : ℝ) (ht : t ∈ Times) : Injective (fderiv ℝ (fun x => G (t,x)) 0) := by
    have h : ContDiffOn ℝ ∞ (fun x => F (t,x)) U :=
      p.smooth.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx => ⟨trivial,hx⟩)
    have d := ((h.contDiffAt (p.op.mem_nhds p.origin)).differentiableAt (by simp)).hasFDerivAt
    have k := (d.fst.prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := (0 : Space)))).fderiv
    rw [show fderiv ℝ (fun x => G (t,x)) 0 = _ from k]
    exact (p.positive t ht).injective_normal
  obtain ⟨A,ha,a⟩ := inverse_slices p.op p.origin p.smooth (fun t ht => (p.positive t ht).injective)
  obtain ⟨B,hb,b⟩ := inverse_slices p.op p.origin gs gi
  let project : Space → Space := fun x => (0,x.2)
  have near : project ⁻¹' (B ∩ U) ∈ 𝓝 (0 : Space) :=
    (show Continuous project by unfold project; fun_prop).continuousAt.preimage_mem_nhds
      (show B ∩ U ∈ 𝓝 (project 0) from inter_mem hb (p.op.mem_nhds p.origin))
  let W := A ∩ (B ∩ U) ∩ project ⁻¹' (B ∩ U)
  refine ⟨W,inter_mem (inter_mem ha (inter_mem hb (p.op.mem_nhds p.origin))) near,
    fun _ h => h.1.2.2,fun t ht => ?_⟩
  obtain ⟨g,l,s⟩ := a t ht
  have sub : W ⊆ A := fun _ h => h.1.1
  refine ⟨⟨g,fun _ h => l (sub h),s.mono (image_mono sub)⟩,fun x hx =>
    ⟨fun h => ?_,p.plane t ht x hx.1.2.2⟩⟩
  obtain ⟨_,k,_⟩ := b t ht
  have hs : project x ∈ B ∩ U := hx.2
  have eq : G (t,x) = G (t,project x) :=
    Prod.ext (h.trans (p.plane t ht _ hs.2 rfl).symm) rfl
  exact congrArg Prod.fst (k.injOn hx.1.2.1 hs.1 eq)

theorem Family.small (p : Family F U) {T : Set Space} (hT : IsOpen T) (z : (0 : Space) ∈ T) :
    ∃ W ∈ 𝓝 (0 : Space), ∀ t ∈ Times, MapsTo (fun x => F (t,x)) W T := by
  apply uniform
  · exact fun _ _ _ sub h => h.mono_left sub
  intro t ht
  have hu : IsOpen ((univ : Set ℝ) ×ˢ U) := isOpen_univ.prod p.op
  have f := (p.smooth.contDiffAt (hu.mem_nhds (show (t,(0 : Space)) ∈ univ ×ˢ U from
    ⟨trivial,p.origin⟩))).continuousAt
  have hmem : F ⁻¹' T ∈ 𝓝 (t,(0 : Space)) := f.preimage_mem_nhds (hT.mem_nhds
    (by rw [p.center t ht]; exact z))
  obtain ⟨I,hi,W,hw,h⟩ := mem_nhds_prod_iff.mp hmem
  exact ⟨I,hi,W,hw,fun u hu x hx => h (show (u,x) ∈ I ×ˢ W from ⟨hu,hx⟩)⟩

def segment (R : Op) (f : Space → Space) (z : ℝ × Space) : Space :=
  (1-z.1) • R z.2 + z.1 • f z.2

theorem family_segment {R : Op} {f : Space → Space}
    (op : IsOpen U) (z : (0 : Space) ∈ U) (h : ContDiffOn ℝ ∞ f U)
    (hf : f 0 = 0) (p : ∀ x ∈ U, x.1 = 0 → (f x).1 = 0)
    (q : ∀ v, (R (0,v)).1 = 0)
    (k : ∀ t ∈ Times, Positive ((1-t) • R + t • fderiv ℝ f 0)) :
    Family (segment R f) U := by
  constructor
  · exact op
  · exact z
  · have hs : ContDiffOn ℝ ∞ (fun z : ℝ × Space => f z.2) (univ ×ˢ U) :=
      h.comp contDiffOn_snd (fun _ e => e.2)
    exact ((contDiffOn_const.sub contDiffOn_fst).smul
      (R.contDiff.contDiffOn.comp contDiffOn_snd (mapsTo_univ _ _))).add (contDiffOn_fst.smul hs)
  · intro t _
    simp [segment,hf]
  · rintro t _ ⟨u,v⟩ hx hu
    change u = 0 at hu
    subst u
    have h0 : (f (0,v)).1 = 0 := p _ hx rfl
    simp [segment,q,h0]
  · intro t ht
    have d := ((h.contDiffAt (op.mem_nhds z)).differentiableAt (by simp)).hasFDerivAt
    have df := (R.hasFDerivAt.const_smul (1-t)).add (d.const_smul t)
    rw [show fderiv ℝ (fun x => segment R f (t,x)) 0 = _ from df.fderiv]
    exact k t ht

end Brunnian.Germs
