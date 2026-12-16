module

public import Brunnian.Collar.Basic

/-! # Smooth collar motions that are stationary near the outer edge -/

@[expose] public section
noncomputable section
namespace Brunnian.SmoothCollar

open Set Function
open scoped ContDiff Classical

variable {X : Four} (d : SmoothCollar X) {x : V}

def push (x : V) (s : ℝ) : V :=
  if x ∈ d.strip then d.c (s,d.foot x) else x

theorem push_on (hx : x ∈ d.strip) (s : ℝ) : d.push x s = d.c (s,d.foot x) :=
  ite_eq_left hx

theorem push_off (hx : x ∉ d.strip) (s : ℝ) : d.push x s = x := ite_eq_right hx

theorem push_same (x : V) : d.push x (d.ht x) = x := by
  by_cases hx : x ∈ d.strip
  · exact (d.push_on hx _).trans (d.right hx)
  exact d.push_off hx _

theorem push_mem (hx : x ∈ d.strip) {s : ℝ} (hs : s ∈ Times) :
    d.push x s ∈ d.strip :=
  ⟨(s,d.foot x),⟨hs,(d.coords hx).2⟩,(d.push_on hx s).symm⟩

theorem push_coords (hx : x ∈ d.strip) {s : ℝ} (hs : s ∈ Times) :
    d.ht (d.push x s) = s ∧ d.foot (d.push x s) = d.foot x := by
  rw [d.push_on hx]
  exact d.at_height hs (d.coords hx).2

theorem push_c {z : ℝ × V} (hz : z ∈ collarDomain X) (s : ℝ) :
    d.push (d.c z) s = d.c (s,z.2) := by
  rw [d.push_on (mem_image_of_mem _ hz),foot,d.left hz]

/-- Smoothness on an arbitrary parameter space also handles the full
homotopy and the smooth inverse on a proper subregion. -/
theorem smooth_push {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z : Set E} {f : E → V} {u : E → ℝ}
    (hf : SmoothOn f Z) (hm : MapsTo f Z X.pts) (hu : SmoothOn u (Z ∩ f ⁻¹' d.strip))
    (hs : MapsTo u (Z ∩ f ⁻¹' d.strip) Times)
    (eq : ∀ z ∈ Z ∩ f ⁻¹' d.strip, 3/4 ≤ d.ht (f z) → u z = d.ht (f z)) :
    SmoothOn (fun z => d.push (f z) (u z)) Z := by
  apply SmoothOn.of_local
  intro z hz
  obtain ⟨U,ho,hzU,a⟩ := d.patches (hm hz)
  obtain ⟨W,hw,e⟩ := continuousOn_iff'.mp hf.continuousOn U ho
  have h : MapsTo f (Z ∩ W) (X.pts ∩ U) :=
    fun _ b => ⟨hm b.1,(e.ge ⟨b.2,b.1⟩).1⟩
  refine ⟨W,hw,(e.le ⟨hzU,hz⟩).1,?_⟩
  rcases a with l | r
  · have m : MapsTo f (Z ∩ W) d.strip := fun _ b => l (h b)
    have i : Z ∩ W ⊆ Z ∩ f ⁻¹' d.strip := fun _ b => ⟨b.1,m b⟩
    have p := Bing.smooth_pair (hu.mono i) (d.smooth_foot.comp (hf.mono inter_subset_left) m)
    refine (d.smooth.comp p (fun _ b => ⟨hs (i b),(d.coords (m b)).2⟩)).congr ?_
    exact fun _ b => d.push_on (m b) _
  · refine (hf.mono inter_subset_left).congr ?_
    intro y hy
    by_cases k : f y ∈ d.strip
    · simp only [eq y ⟨hy.1,k⟩ (r _ (h hy) k),push_same]
    exact d.push_off k _

theorem smooth_height {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z : Set E} {f : E → V} (hf : SmoothOn f Z) :
    SmoothOn (fun z => d.ht (f z)) (Z ∩ f ⁻¹' d.strip) :=
  d.smooth_ht.comp (hf.mono inter_subset_left) (fun _ h => h.2)

end Brunnian.SmoothCollar
