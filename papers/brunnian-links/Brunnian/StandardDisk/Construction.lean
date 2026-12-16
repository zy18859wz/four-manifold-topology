module

public import Brunnian.StandardDisk.Family
public import Brunnian.Relative.Complete

/-!
# A single construction for the whole family

Keep the pattern, companion motion, and two collections of satellites.
The round hemisphere chart gives one capping. The same smooth motion
of the round sphere returns every cap to a satellite for the original
companion.
-/

@[expose] public section
noncomputable section
namespace Brunnian.StandardDisk
open Set Function KnotUnits
open Relative.Uniform
open Appendix (E)
open StandardSphere (pad)
open scoped ContDiff Manifold

variable {m : ℕ} {M : Four}

/-- The geometric witnesses behind one family, including the common
meridian markings of the two presentations of each capped link. -/
structure Construction (K : Tubed M) (U : Link m) (L : ℕ → Link m) where
  chart : Relative.StandardChart U.coordinates
  pattern : Pattern chart
  moved : Tubed M
  motion : Motion true (sphere 4) ∅
  north : ℕ → LinkData (Fin m)
  original : ℕ → LinkData (Fin m)
  exterior : ℕ → Four
  satellite : ∀ n, Satellite moved (axisWord (axisFamily m n)) pattern.U (north n)
  returned : ∀ n, Satellite K (axisWord (axisFamily m n)) pattern.U (original n)
  move : moved.tube = motion.last ∘ K.tube
  companion : Hypothesis11 moved
  replacement : ∀ n, DoubleMember pattern motion (axisFamily m n) (exterior n)
    (satellite n) (returned n)
  north_family : SphereFamily north (fun _ => pattern.U)
  original_family : SphereFamily original (fun _ => pattern.U)
  disks : Relative.DiskFamily U.coordinates (fun n => chart.cut (north n)) exterior
  coordinates : ∀ n, (L n).coordinates = chart.cut (north n)

variable {K : Tubed M} {U : Link m} {L : ℕ → Link m}

namespace Construction

variable (C : Construction K U L)

def double : DoubleChart := DoubleChart.ofRelative (C.chart.double standard_disks)

theorem standard_cap (V : Appendix.Link 2 m) (e : V.coordinates = C.pattern.U.L) :
    C.double.capWith U U = V.component :=
  DoubleChart.cap_eq _ U U V ((C.chart.doubled standard_disks).trans
    (C.pattern.source.symm.trans e.symm))

theorem cap (n : ℕ) (V : Appendix.Link 2 m) (e : V.coordinates = (C.north n).L) :
    C.double.capWith U (L n) = V.component := by
  apply DoubleChart.cap_eq
  rw [C.coordinates,(C.replacement n).moved.cap,e]

theorem caps (P : SpectrumInputs) :
    ∃ (S : ℕ → Appendix.Link 2 m) (V : Appendix.Link 2 m),
      C.double.capWith U U = V.component ∧
      (∀ n, C.double.capWith U (L n) = (S n).component) ∧
      Appendix.Link.SatelliteFamily S V := by
  obtain ⟨S,V,e,v,_⟩ := C.north_family.mathlib
  exact ⟨S,V,C.standard_cap V v,fun n => C.cap n _ (e n),C.north_family.satellites P e v⟩

/-- The motion inverse is evaluated on all of the sphere, independently
of the exponent tuple, and has the exact prescribed coordinate formula. -/
theorem return_motion :
    ∃ J : Appendix.SmoothMotion 4, ∀ x,
      backMap C.motion (StandardSphere.point x) = StandardSphere.point (J.atTime 1 x) := by
  have trace (H : Motion true (sphere 4) (StandardSphere.point '' (∅ : Set (Appendix.S 4)))) :
      ∃ J : Appendix.SmoothMotion 4, ∀ x,
        H.last (StandardSphere.point x) = StandardSphere.point (J.atTime 1 x) := by
    obtain ⟨J,t,_⟩ := StandardSphere.recover_smooth (by decide) H
    refine ⟨J,fun x => ?_⟩
    have h := t 1 x
    rw [StandardSphere.clock_one] at h
    exact congrArg Prod.snd h
  have a : StandardSphere.point '' (∅ : Set (Appendix.S 4)) = ∅ := image_empty _
  rw [a] at trace
  exact trace (C.motion.symm (empty_subset _))

/-- In the second fixed coordinate system, every glued link is literally
the satellite with the initially supplied companion and axis. -/
theorem original_caps (P : SpectrumInputs) :
    ∃ (J : Appendix.SmoothMotion 4) (S : ℕ → Appendix.Link 2 m) (V : Appendix.Link 2 m),
      (∀ x, backMap C.motion (StandardSphere.point x) = StandardSphere.point (J.atTime 1 x)) ∧
      (∀ n, (S n).coordinates = (C.original n).L) ∧
      (∀ n i, J.atTime 1 '' C.double.capWith U (L n) i = (S n).component i) ∧
      Appendix.Link.SatelliteFamily S V := by
  obtain ⟨S,V,e,v,_⟩ := C.original_family.mathlib
  obtain ⟨J,j⟩ := C.return_motion
  refine ⟨J,S,V,j,e,?_,C.original_family.satellites P e v⟩
  intro n i
  apply (StandardSphere.mark_iff (by decide : 4 < 10) j _ _).mpr
  change backMap C.motion '' (StandardSphere.point '' C.double.capWith U (L n) i) =
    (S n).coordinates i
  rw [double,DoubleChart.cap_image,C.coordinates,(C.replacement n).moved.cap,e,
    (C.replacement n).returned.link]

theorem exteriors :
    ∃ (A : Set (E 4)) (F : ℕ → Set (E 4)), U.Exterior A ∧
      Diffeomorphic (pad 4 '' A) C.pattern.A.pts ∧
      ∀ n, (L n).Exterior (F n) ∧ Diffeomorphic (pad 4 '' F n) (C.exterior n).pts ∧
        (L n).InCollar U ∧ Nonempty (F n ≃ₜ A) := by
  obtain ⟨A,hA,a⟩ := recover_exterior C.pattern.exterior
  have p (n : ℕ) : Relative.DiskExterior (L n).coordinates (C.exterior n) := by
    rw [C.coordinates]
    exact (C.disks.members n).exterior
  choose F hF f using fun n => recover_exterior (p n)
  exact ⟨A,F,hA,a,fun n => ⟨hF n,f n,matched (C.replacement n).replacement
    (C.coordinates n) a (f n)⟩⟩

include C

theorem distinct : Pairwise fun i j => (L i).Distinct (L j) := by
  intro i j hij
  have h := C.disks.distinct hij
  constructor
  · rw [(L i).pair_diff_iff,C.coordinates,C.coordinates]
    exact h.pair
  · rw [← (L i).complement_diff_iff,C.coordinates,C.coordinates]
    exact h.complement

theorem exotic (P : SpectrumInputs) (R : Relative.AxisChoice) (hm : 2 ≤ m) (u : U.Parallel) :
    Link.ExoticFamily L U := by
  obtain ⟨A,F,hA,_,h⟩ := C.exteriors
  obtain ⟨S,V,x,y,z⟩ := C.caps P
  refine ⟨fun n => ?_,C.distinct,⟨A,F,hA,fun n => ⟨(h n).1,(h n).2.2.2⟩⟩,C.double,S,V,x,y,z⟩
  have d := C.disks.members n
  refine ⟨hm,u,(h n).2.2.1,fun D hd => ?_,?_,?_⟩
  · rw [(L n).sublink_iff,C.coordinates]
    exact d.proper D hd
  · rw [(L n).pair_diff_iff,C.coordinates]
    exact d.exotic
  · rw [← (L n).complement_diff_iff,C.coordinates]
    exact (Relative.nonstandard R C.chart
      (C.replacement n).moved.spectra.compact.excluded d.interior).1

end Construction
end Brunnian.StandardDisk
