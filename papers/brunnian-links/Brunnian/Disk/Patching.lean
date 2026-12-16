module

public import Brunnian.Disk.Install

/-!
# Smoothness and joint continuity in the tube charts
-/

@[expose] public section
noncomputable section
namespace Brunnian.Relative.Tube

open Set Function Fibers Branched

variable {ι : Type} [Finite ι] {L : ι → Region} {u : ι → V → V} {A B : Region}
    {f : V → V} {H : ℝ → V → V} {r : ℝ}

variable (h : DiskTubes L u)
include h

theorem installed_smooth (a : A ⊆ block) (m : MapsTo f A block)
    (hr : r < 1) (e : ∀ z ∈ A, r ≤ fstSq z → f z = z) (s : SmoothOn f A) :
    SmoothOn (act u f) (installed u A) := by
  apply SmoothOn.of_local
  intro x hx
  obtain ⟨O,ho,hxO,w⟩ := patches h a hr hx
  refine ⟨O,ho,hxO,?_⟩
  rcases w with b|⟨i,k,hk,mk,g⟩
  · exact (SmoothOn.id _).congr fun _ hy => fixed_outside h a e hy.1 (disjoint_left.mp b hy.2)
  exact ((h.emb i).smooth.comp (s.comp hk mk) (m.comp mk)).congr (g f)

theorem installed_continuous (a : A ⊆ block) (m : MapsTo f A block)
    (hr : r < 1) (e : ∀ z ∈ A, r ≤ fstSq z → f z = z) (s : ContinuousOn f A) :
    ContinuousOn (act u f) (installed u A) := by
  apply continuousOn_of_locally_continuousOn
  intro x hx
  obtain ⟨O,ho,hxO,w⟩ := patches h a hr hx
  refine ⟨O,ho,hxO,?_⟩
  rcases w with b|⟨i,k,hk,mk,g⟩
  · exact continuousOn_id.congr fun _ hy => fixed_outside h a e hy.1 (disjoint_left.mp b hy.2)
  exact ((h.emb i).smooth.continuousOn.comp (s.comp hk.continuousOn mk)
    (m.comp mk)).congr (g f)

theorem installed_track (a : A ⊆ block) (m : ∀ t ∈ Times, MapsTo (H t) A block)
    (hr : r < 1) (e : ∀ t ∈ Times, ∀ z ∈ A, r ≤ fstSq z → H t z = z)
    (s : ContinuousOn (fun p : ℝ × V => H p.1 p.2) (TrackSpace A)) :
    ContinuousOn (fun p : ℝ × V => act u (H p.1) p.2) (TrackSpace (installed u A)) := by
  apply continuousOn_of_locally_continuousOn
  intro x hx
  obtain ⟨O,ho,hxO,w⟩ := patches h a hr hx.2
  refine ⟨_,ho.preimage continuous_snd,hxO,?_⟩
  rcases w with b|⟨i,k,hk,mk,g⟩
  · exact continuousOn_snd.congr fun y hy =>
      fixed_outside h a (e _ hy.1.1) hy.1.2 (disjoint_left.mp b hy.2)
  let S := TrackSpace (installed u A) ∩ Prod.snd ⁻¹' O
  have p : MapsTo Prod.snd S (installed u A ∩ O) := fun _ hy => ⟨hy.1.2,hy.2⟩
  have q : MapsTo (fun y : ℝ × V => (y.1,k y.2)) S (TrackSpace A) :=
    fun _ hy => ⟨hy.1.1,mk (p hy)⟩
  have c := s.comp (continuousOn_fst.prodMk (hk.continuousOn.comp continuousOn_snd p)) q
  exact ((h.emb i).smooth.continuousOn.comp c (fun _ hy =>
    m _ hy.1.1 (mk (p hy)))).congr fun y hy => g (H y.1) (p hy)

theorem install_diff (a : A ⊆ block) (b : B ⊆ A)
    (hr : r < 1) (e : ∀ z ∈ A, r ≤ fstSq z → f z = z) (d : IsDiff f A B) :
    IsDiff (act u f) (installed u A) (installed u B) := by
  obtain ⟨g,hg,l,q⟩ := d.inverse_exists
  have m := d.maps.mono_right (b.trans a)
  have n := hg.maps.mono_right a
  have eq (z) (hz : z ∈ B) (p : r ≤ fstSq z) : g z = z :=
    (congrArg g (e z (b hz) p).symm).trans (l (b hz))
  exact ⟨⟨installed_maps h a d.maps,installed_smooth h a m hr e d.smooth,
    _,installed_left h a m l,(installed_smooth h (b.trans a) n hr eq hg.smooth).mono
      (installed_maps h a d.maps).image_subset⟩,
    fun y hy => ⟨_,installed_maps h (b.trans a) hg.maps hy,installed_left h (b.trans a) n q hy⟩⟩

theorem install_top (a : A ⊆ block) (b : B ⊆ A)
    (hr : r < 1) (e : ∀ z ∈ A, r ≤ fstSq z → f z = z) (d : TopIso f A B) :
    TopIso (act u f) (installed u A) (installed u B) := by
  obtain ⟨g,hg,l,q⟩ := d.inverse_exists
  have m := d.maps.mono_right (b.trans a)
  have n := hg.maps.mono_right a
  have eq (z) (hz : z ∈ B) (p : r ≤ fstSq z) : g z = z :=
    (congrArg g (e z (b hz) p).symm).trans (l (b hz))
  exact ⟨installed_maps h a d.maps,installed_continuous h a m hr e d.continuous,
    _,installed_maps h (b.trans a) hg.maps,
    installed_continuous h (b.trans a) n hr eq hg.continuous,installed_left h a m l,
    installed_left h (b.trans a) n q⟩

end Brunnian.Relative.Tube
