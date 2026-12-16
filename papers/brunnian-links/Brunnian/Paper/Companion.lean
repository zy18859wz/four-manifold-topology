module

public import Brunnian.Paper.Bing
public import Brunnian.CoveringLink.Components

/-!
# The hypothesis of BBMT Question E

The supplied companion itself is topologically ambiently unknotted
and has no smooth unknotting. The compact exterior identification
extends the prescribed inverse coordinates, so the resulting
homeomorphism from the standard sphere is smooth on a whole disk.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function KnotUnits

variable {M : Four} {K : Tubed M}

theorem KnotUnits.Tubed.topological_unknot (K : Tubed M)
    (p : TopologicalInputs) (r : RoundInputs) (d : SphereDisks) (u : DiskIsotopy)
    (hm : M.pts = sphere 4) (z : Nonempty (K.ext.π ≃* Zed)) :
    Isotopic false (sphere 4) ∅ (fun _ : Unit => K.knot) (fun _ => belt) := by
  obtain ⟨f,hf,hb⟩ := K.topological_exterior p hm z K.marking
  obtain ⟨e,he,ef,_⟩ := hf.inverse_exists
  obtain ⟨a,ha,la,_⟩ := Round.h_emb.onto_image.inverse_exists
  obtain ⟨b,hb',lb,_⟩ := Round.k_emb.onto_image.inverse_exists
  have eq (x : V) (hx : x ∈ seam) : (e ∘ a) (Round.h x) = K.tube x := by
    have h : f (K.tube x) = x := (hb (K.tube_face.maps hx)).trans (K.mark_tube hx)
    simp only [comp_apply,la (seam_subset_handle hx)]
    exact (congrArg e h.symm).trans (ef (edge_subset (K.tube_face.maps hx)))
  have agree : EqOn (e ∘ a) (K.tube ∘ b) (Round.h '' handle ∩ Round.k '' cap) := by
    rw [Round.overlap]
    rintro _ ⟨x,hx,rfl⟩
    rw [eq x hx,Round.seam_agree hx,comp_apply,lb (seam_subset_cap hx)]
  have meet : (e ∘ a) '' (Round.h '' handle ∩ Round.k '' cap) =
      K.ext.pts ∩ K.tube '' cap := by
    rw [Round.overlap,K.decomposition.2,r.capFace,← image_comp]
    exact image_congr eq
  have c := p.standard.compact.image_of_continuousOn Round.h_emb.smooth.continuousOn
  have c' := r.capCompact.image_of_continuousOn Round.k_emb.smooth.continuousOn
  obtain ⟨g,hg,_,hk⟩ := (he.comp ha.top).join (K.emb.onto_image.top.comp hb'.top)
    c c' agree meet Round.cover (K.decomposition.1.trans hm)
  have tube : EqOn (g ∘ Round.k) K.tube cap := fun x hx =>
    (hk ⟨x,hx,rfl⟩).trans (congrArg K.tube (lb hx))
  have im : g '' belt = K.knot := by
    have t := image_congr (tube.mono belt_subset_cap)
    rw [image_comp,Round.k_belt] at t
    exact t
  have patch : IsEmb (g ∘ Round.k ∘ NormalChart.small) (disk 4) (sphere 4) :=
    ((Partner.emb_target K.emb hm.le).comp NormalChart.small_emb).congr
      (fun _ hx => tube (NormalChart.small_emb.maps hx))
  exact hg.unlink r d u (Round.k_emb.comp NormalChart.small_emb) patch
    (bounds_iff_spanned.mp Stereo.belt_bounds) (fun _ => im)

theorem Hypothesis11.exotic_component (h : Hypothesis11 K)
    (g : Library.Geometry) (t : Library.Surfaces)
    (r : Library.Rigidity) (c : SmoothCollars) : ExoticComponent K.knot := by
  have hm := h.1
  have e : Diffeomorphic M.pts (sphere 4) := by rw [hm]
  have sub : K.knot ⊆ sphere 4 := K.knot_subset.trans hm.le
  have closed : M.Closed := by
    obtain ⟨S,hS,cs⟩ := standard_round_inputs.sphereModel
    unfold Body.Closed Body.Compact
    rw [hm,← hS]
    exact cs
  have uniq : TubeUniqueness := TubularUniqueness.spheres t.tubes
  obtain ⟨O,ho,_,⟨i⟩⟩ := K.open_equivalence standard_round_inputs.capFace closed
  rw [Tubed.complement,hm] at ho
  have top := K.topological_unknot (g.topological r c) standard_round_inputs
    (standard_sphere_disks g.disks) (Disks.standard_disks_move g.disks) hm h.2.1
  have un := bounds_iff_spanned.mp Stereo.belt_bounds
  refine ⟨?_,⟨_,un,top⟩,?_,⟨O,ho,⟨i.symm.trans h.2.1.some⟩⟩,?_⟩
  · exact (un.system.spheres ()).trans ⟨_,K.emb.onto_image.restrict_image belt_subset_cap⟩
  · intro hu
    have b := bounds_iff_spanned.mpr ((unlinked_iff (fun _ : Unit => sub)).mp hu)
    rw [← hm] at b
    have q := K.standard_of_unknotted standard_round_inputs
      (standard_neighborhoods g.disks uniq) e b
    exact h.2.2 ((q.inside 4).trans (Library.products c).openHandle)
  · have q := K.complement_interior (standard_absorb uniq) standard_round_inputs.capFace closed
    rw [Tubed.complement,hm] at q
    exact fun j => h.2.2 (q.symm.trans j)

theorem Paper.question_E (g : Library.Geometry) (s : Library.Smoothing)
    (d : Library.Doubles) (l : Library.Lifting) (t : Library.Surfaces)
    (r : Library.Rigidity) (b : Bing.SmoothingThree)
    (e : CompanionExists) (P : Bing.Parameters) (D : Bing.Disks) :
    ∃ (X : Four) (J : Tubed X) (R : Bing.Rounding P D),
      X.pts = sphere 4 ∧ ExoticComponent J.knot ∧ Bing.ExactClasp P D R.pattern ∧
      ExoticBrunnian (R.double J) R.surface := by
  obtain ⟨X,J,h⟩ := e
  obtain ⟨R,_,exactCrossings,_,exotic⟩ := Paper.bing_double_exact g s d l t r b h P D
    (fun _ => univ) (fun _ => isOpen_univ) (fun _ => subset_univ _)
  exact ⟨X,J,R,h.1,h.exotic_component g t r s.collar,exactCrossings,exotic⟩

end Brunnian
