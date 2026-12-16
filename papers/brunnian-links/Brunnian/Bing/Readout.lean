module

public import Brunnian.Bing.Crossings
public import Brunnian.Bing.DualBasis
public import Brunnian.Algebra.Words
public import Brunnian.Links.Avoidance

/-!
# The axis word in the open complement

Fix one dual basis and a common family of whiskers. The four arcs
give the successive factors of the commutator. Concatenation and the
identification of a full period with the embedded generator use the
fundamental groupoid of the actual open complement.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bing
open Set Function Real KnotUnits

def word := axisWord (fun _ : Fin 2 => 1)

theorem word_formula : word = FreeGroup.of 0 * FreeGroup.of 1 *
    (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹ := by
  simp only [word,axisWord_two,pow_one,commutatorElement_def]

/-- Independent three-dimensional smoothing and cut-system inputs.
For an already rounded pattern, no existence of rounding is needed. -/
structure PatternInputs : Prop where
  endDisk : EndSchoenflies
  smoothing : SmoothingThree
  cut : CutInputs

namespace Rounding
variable {P : Parameters} {D : Disks} (R : Rounding P D)
    {L : LinkData (Fin 2)}

theorem open_tube (Q : LinkInputs) (S : LinkShapes) (he : L.L = R.surface) :
    IsEmb Round.h handle (int4 L.O.pts) := by
  apply Round.h_emb.restrict Subset.rfl
  intro x hx
  have hz : Round.h x ∈ (⋃ i, L.L i)ᶜ := by
    intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    rw [he] at hi
    exact disjoint_left.mp (R.clear S.capFace i) hi ⟨x,hx,rfl⟩
  exact Partner.inside_of_agree (Q.sphere_interior.ge (Round.h_emb.maps hx))
    (L.support_closed S).isOpen_compl hz (by rw [L.open_eq,sdiff_eq,inter_assoc,inter_self])

theorem read (Q : PatternInputs) (A : RecognitionInputs) (he : L.L = R.surface)
    (ht : IsEmb Round.h handle (int4 L.O.pts)) :
    ∃ m : FreeGroup (Fin 2) ≃* L.O.π, MeridianBasis L.O L.u m ∧
      Represents L.O Round.h (m word) := by
  obtain ⟨b,hb,eb,fb⟩ := R.parametrizations Q.endDisk Q.smoothing A.shapes.diskFace
  have hd : Pairwise fun i j => Disjoint (b i '' disk 3) (b j '' disk 3) := by
    intro i j hij
    simpa only [eb] using R.disjoint hij
  have hn (i : Fin 2) : Coorients (across (P.θ i)) (b i '' disk 3) := by
    rw [eb]
    exact coorients (R.body_sub i)
  obtain ⟨m,δ,hm,dual⟩ := dual_meridians Q.cut A L b (fun i => across (P.θ i)) hb hd
    (by rw [he];exact fb) hn
  rw [show (fun i => b i '' disk 3) = R.body from funext eb] at dual
  have ha (t : ℝ) : axis t ∈ L.O.pts := inside_subset (ht.maps.image_subset (axis_in t))
  let γ : C(ℝ,L.O.pts) := ⟨fun t => ⟨axis t,ha t⟩,smooth_axis.continuous.subtype_mk _⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := R.passages γ (fun _ => rfl)
  have hγ : arc δ γ start (start + period) = m word := by
    rw [split_arc δ γ start (π+P.α/2),split_arc δ γ start (π/2),
      split_arc δ γ start (P.α/2),dual h₁,dual h₂,dual h₃,dual h₄,word_formula]
    norm_num
  have hc : IsEmb Round.h (sphere 1) L.O.pts :=
    ht.restrict core_sub (fun _ hx => inside_subset (ht.maps (core_sub hx)))
  exact ⟨m,hm,hγ ▸ arc_represents A.shapes.circle δ hc γ (fun t => (axis_fixed t).symm) start⟩

theorem open_pattern (Q : PatternInputs) (A : RecognitionInputs) :
    ∃ (L : LinkData (Fin 2)) (m : FreeGroup (Fin 2) ≃* L.O.π),
      L.L = R.surface ∧ Spanned L.L (sphere 4) ∧ MeridianBasis L.O L.u m ∧
      IsEmb Round.h handle (int4 L.O.pts) ∧ Represents L.O Round.h (m word) := by
  have hu := R.unlink Q.endDisk Q.smoothing A.shapes.diskFace
  obtain ⟨L,he⟩ := link_of_system A.link hu.system
  have ht := R.open_tube A.link A.shapes he
  obtain ⟨m,hm,hr⟩ := R.read Q A he ht
  exact ⟨L,m,he,by rw [he];exact hu,hm,ht,hr⟩

end Rounding
end Brunnian.Bing
