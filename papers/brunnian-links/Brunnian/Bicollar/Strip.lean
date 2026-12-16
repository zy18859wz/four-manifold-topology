module

public import Brunnian.Bicollar.Normal

/-!
# A uniform strip around a compact disk

Compactness allows one width simultaneously controlling the normal
derivative and the disjointness neighborhoods. Rolle's theorem excludes
any other zero in that strip, including above the rim.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bicollar.Chart
open Set Function Filter Topology
open scoped ContDiff

variable {b : V → V} {F : V → ℝ} {O : Region} {w : Chart b} {c : ℝ}

structure Strip (w : Chart b) (F : V → ℝ) (O : Region) (c : ℝ) : Prop where
  co : Bing.Coorients F (b '' disk 3)
  pos : 0 < c
  control : ∀ t ∈ Ioo (-c) c, ∀ x ∈ disk 3, w.coord (x+t • vertical) ∈ O ∧
    fderiv ℝ (F ∘ w.coord) (x+t • vertical) vertical ≠ 0

theorem strip (w : Chart b) (hF : Bing.Coorients F (b '' disk 3))
    (ho : IsOpen O) (h : b '' disk 3 ⊆ O) : ∃ c, Strip w F O c := by
  let Z (p : ℝ × V) := p.2 + p.1 • vertical
  let H := fun z => fderiv ℝ (F ∘ w.coord) z vertical
  have hz : Continuous Z := by unfold Z; fun_prop
  have hH : Continuous H :=
    ((hF.smooth.comp w.smooth).continuous_fderiv (by simp)).clm_apply continuous_const
  have op : IsOpen (Z ⁻¹' (w.coord ⁻¹' O ∩ H ⁻¹' {0}ᶜ)) :=
    ((ho.preimage w.smooth.continuous).inter
      (isClosed_singleton.isOpen_compl.preimage hH)).preimage hz
  have z : {(0:ℝ)} ×ˢ disk 3 ⊆ Z ⁻¹' (w.coord ⁻¹' O ∩ H ⁻¹' {0}ᶜ) := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    change t = 0 at ht
    subst t
    simp only [mem_preimage,Z,zero_smul,add_zero,mem_inter_iff]
    refine ⟨?_,w.normal hF hx⟩
    rw [w.coord_eq (three_four hx.1),w.on_disk hx]
    exact h (mem_image_of_mem _ hx)
  obtain ⟨I,W,oi,_,si,sw,k⟩ :=
    generalized_tube_lemma isCompact_singleton (Relative.compact_disk 3) op z
  obtain ⟨ε,hε,m⟩ := Metric.isOpen_iff.mp oi 0 (si (mem_singleton _))
  refine ⟨ε,hF,hε,fun t ht x hx => ?_⟩
  have tj : t ∈ I := m (by rwa [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt])
  exact k (show (t,x) ∈ I ×ˢ W from ⟨tj,sw hx⟩)

namespace Strip

variable (p : Strip w F O c)
include p

theorem regular_line {x : V} (t : ℝ) :
    HasDerivAt (fun u : ℝ => (F ∘ w.coord) (x+u • vertical))
      (fderiv ℝ (F ∘ w.coord) (x+t • vertical) vertical) t := by
  have d : HasDerivAt (fun u : ℝ => x+u • vertical) vertical t := by
    simpa using (((hasDerivAt_id' t).smul_const vertical).const_add x)
  exact ((p.co.smooth.comp w.smooth).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t d

theorem only_zero {x : V} (hx : x ∈ disk 3) {t : ℝ} (ht : t ∈ Ioo (-c) c)
    (e : (F ∘ w.coord) (x+t • vertical) = 0) : t = 0 := by
  let g := fun u : ℝ => (F ∘ w.coord) (x+u • vertical)
  have z : g 0 = 0 := by simp only [g,zero_smul,add_zero,w.zero p.co hx]
  have cg : Continuous g := continuous_iff_continuousAt.mpr fun j =>
    (p.regular_line (x := x) j).continuousAt
  have no {s : ℝ} (hs : s ∈ Ioo (-c) c) : deriv g s ≠ 0 :=
    (p.regular_line (x := x) s).deriv.symm ▸ (p.control s hs x hx).2
  rcases lt_trichotomy t 0 with h | h | h
  · obtain ⟨s,hs,l⟩ := exists_deriv_eq_zero h cg.continuousOn (e.trans z.symm)
    exact (no ⟨ht.1.trans hs.1,hs.2.trans p.pos⟩ l).elim
  · exact h
  obtain ⟨s,hs,l⟩ := exists_deriv_eq_zero h cg.continuousOn (z.trans e.symm)
  exact (no ⟨(neg_lt_zero.mpr p.pos).trans hs.1,hs.2.trans ht.2⟩ l).elim

theorem in_open {x : V} (hx : x ∈ slab c) : w.f x ∈ O := by
  have h := (p.control (x 3) hx.2.2 _ (proj_disk hx.2.1.le)).1
  rwa [← split,fixed hx.1,w.coord_eq hx.1] at h

theorem level {x : V} (hx : x ∈ slab c) :
    F (w.f x) = 0 ↔ x 3 = 0 := by
  have u := proj_disk hx.2.1.le
  constructor
  · intro e
    apply p.only_zero u hx.2.2
    rwa [← split,fixed hx.1,comp_apply,w.coord_eq hx.1]
  intro e
  have v := split x
  rw [fixed hx.1,e,zero_smul,add_zero] at v
  have a := w.zero p.co u
  rwa [← v,comp_apply,w.coord_eq hx.1] at a

end Strip
end Brunnian.Bicollar.Chart
