module

public import Brunnian.Disk.Patching

/-!
# A common inclusion homotopy equivalence

The deformation stays in the smaller region on inputs from that region.
It need not fix those points individually at intermediate times.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Relative.Tube

open Set Function ContinuousMap Fibers

variable {A B C : Region} {H : ℝ → V → V}

theorem deformation_restrict
    (s : ContinuousOn (fun p : ℝ × V => H p.1 p.2) (TrackSpace A))
    (start : EqOn (H 0) _root_.id A) (sub : C ⊆ A) (m : ∀ t ∈ Times, MapsTo (H t) C C)
    (f : C(C,C)) (e : ∀ x, (f x).val = H 1 x.val) :
    f.Homotopic (ContinuousMap.id C) := by
  apply ContinuousMap.Homotopic.symm
  refine ⟨⟨⟨fun w => ⟨H w.1.val w.2.val,m _ w.1.property w.2.property⟩,
    ?_⟩,fun x => Subtype.ext (start (sub x.property)),fun x => Subtype.ext (e x).symm⟩⟩
  exact Continuous.subtype_mk (s.comp_continuous
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)) (fun w => ⟨w.1.property,sub w.2.property⟩)) _

theorem deformation (sub : B ⊆ A)
    (s : ContinuousOn (fun p : ℝ × V => H p.1 p.2) (TrackSpace A))
    (start : EqOn (H 0) _root_.id A) (stop : MapsTo (H 1) A B)
    (m : ∀ t ∈ Times, MapsTo (H t) A A) (n : ∀ t ∈ Times, MapsTo (H t) B B) :
    ∃ e : B ≃ₕ A, ∀ x, (e x).val = x.val := by
  have c : ContinuousOn (H 1) A := s.comp (continuousOn_const.prodMk continuousOn_id)
    (fun _ hx => ⟨right_mem_Icc.mpr zero_le_one,hx⟩)
  let i := (IsEmb.incl sub).map
  let j : C(A,B) := ⟨stop.restrict (H 1) A B,c.domRestrict.subtype_mk _⟩
  exact ⟨⟨i,j,deformation_restrict s start sub n (j.comp i) (fun _ => rfl),
    deformation_restrict s start Subset.rfl m (i.comp j) (fun _ => rfl)⟩,fun _ => rfl⟩

variable {ι : Type} [Finite ι] {L : ι → Region} {u : ι → V → V} {r : ℝ}

theorem install_deformation (h : DiskTubes L u) (a : A ⊆ block) (b : B ⊆ A)
    (hr : r < 1) (e : ∀ t ∈ Times, ∀ z ∈ A, r ≤ fstSq z → H t z = z)
    (s : ContinuousOn (fun p : ℝ × V => H p.1 p.2) (TrackSpace A))
    (start : EqOn (H 0) _root_.id A) (stop : MapsTo (H 1) A B)
    (m : ∀ t ∈ Times, MapsTo (H t) A A) (n : ∀ t ∈ Times, MapsTo (H t) B B) :
    ∃ d : ↥(installed u B) ≃ₕ ↥(installed u A), ∀ x, (d x).val = x.val :=
  deformation (H := fun t => act u (H t)) (installed_mono _ b)
    (installed_track h a (fun _ ht => (m _ ht).mono_right a) hr e s)
    (installed_fixed h a start) (installed_maps h a stop)
    (fun _ ht => installed_maps h a (m _ ht))
    (fun _ ht => installed_maps h (b.trans a) (n _ ht))

end Brunnian.Relative.Tube
