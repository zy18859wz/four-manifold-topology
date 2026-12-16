module

public import Brunnian.Euclidean.Meridians
public import Brunnian.StandardSphere.Exotic
public import Brunnian.Cyclic.Markings

/-!
# All three conclusions of Theorem A on round spheres

The open complements use the charts of the open subsets of the sphere.
For compact exteriors and closed surgeries we quantify over all choices
of closed tubes and smooth ordinary fillings, including the framings.
The family statement retains the formula in each of these choices.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function Appendix StandardSphere
open scoped Manifold ContDiff

variable {m : ℕ} {L K : Link 2 m} {D U : LinkData (Fin m)}

namespace Appendix.Link

structure ExoticSatellite (L K : Link 2 m) : Prop where
  link : L.ExoticBrunnian K
  connected : PathConnectedSpace L.Complement
  free : ∀ x : L.Complement, ∃ φ, L.SmoothBasis x φ
  top : Nonempty (L.Complement ≃ₜ K.Complement)
  smooth : ¬ Nonempty (L.domain ≃ₘ⟮𝓡 4,𝓡 4⟯ K.domain)
  models : ∃ D U : LinkData (Fin m), L.coordinates = D.L ∧ K.coordinates = U.L
  all_models : ∀ D U : LinkData (Fin m), L.coordinates = D.L → K.coordinates = U.L →
    TheoremAConclusion D U

structure SatelliteFamily (L : ℕ → Link 2 m) (K : Link 2 m) : Prop where
  links : ExoticFamily L K
  individual : ∀ n, (L n).ExoticSatellite K
  complement : Pairwise fun i j =>
    ¬ Nonempty ((L i).domain ≃ₘ⟮𝓡 4,𝓡 4⟯ (L j).domain)
  spectra : ∀ n (D : LinkData (Fin m)), (L n).coordinates = D.L → Spectra D (axisFamily m n)
  different : ∀ i j, i ≠ j → ∀ D C : LinkData (Fin m),
    (L i).coordinates = D.L → (L j).coordinates = C.L → Different D C

theorem connected_of_coordinates (e : L.coordinates = D.L) :
    PathConnectedSpace L.Complement :=
  (L.modelOf D e).homeo.symm.pathConnectedSpace

theorem ExoticSatellite.epi (h : L.ExoticSatellite K) : L.HasMeridionalEpi := by
  let _ := h.connected
  obtain ⟨x⟩ := (inferInstance : Nonempty L.Complement)
  obtain ⟨_,hx⟩ := h.free x
  exact smoothBasis_epi (by decide) hx

theorem SatelliteFamily.open_types {L : ℕ → Link 2 m} (h : SatelliteFamily L K)
    (i j : ℕ) (ne : i ≠ j) :
    Nonempty ((L i).Complement ≃ₜ (L j).Complement) ∧
    ¬ Nonempty ((L i).domain ≃ₘ⟮𝓡 4,𝓡 4⟯ (L j).domain) := by
  obtain ⟨a⟩ := (h.individual i).top
  obtain ⟨b⟩ := (h.individual j).top
  exact ⟨⟨a.trans b.symm⟩,h.complement ne⟩

end Appendix.Link

theorem TheoremAConclusion.satellite (h : TheoremAConclusion D U)
    (P : RecognitionInputs) (e : L.coordinates = D.L) (u : K.coordinates = U.L) :
    L.ExoticSatellite K := by
  have j := L.modelOf D e
  have k := K.modelOf U u
  exact ⟨(L.exotic_iff K).mpr (by rw [e,u]; exact h.exotic),
    Link.connected_of_coordinates e,fun b => (Link.basis_iff e b).mpr h.meridians,
    (j.homeomorphic_iff k).mp h.models.complement,
    fun q => h.models.different.complement ((j.diffeomorphic_iff k).mpr q),⟨D,U,e,u⟩,
    fun _ _ v w => h.change_coordinates P (e.symm.trans v) (u.symm.trans w)⟩

theorem SphereFamily.satellites {D : ℕ → LinkData (Fin m)} {J : ℕ → Link 2 m}
    (h : SphereFamily D (fun _ => U)) (P : SpectrumInputs)
    (e : ∀ i, (J i).coordinates = (D i).L) (u : K.coordinates = U.L) :
    Link.SatelliteFamily J K := by
  have each (i : ℕ) := (h.exotic i).satellite P.links.recognition (e i) u
  refine ⟨⟨fun i => (each i).link,?_⟩,each,?_,?_,?_⟩
  · intro i j ne q
    have k := ((J i).pair_iff (J j) (by decide)).mp q
    rw [e,e] at k
    exact (h.distinct ne).pair k
  · intro i j ne q
    exact (h.distinct ne).complement
      ((((J i).modelOf (D i) (e i)).diffeomorphic_iff
        ((J j).modelOf (D j) (e j))).mpr q)
  · intro n C v
    obtain ⟨a⟩ := LinkData.change_coordinates P.links.recognition ((e n).symm.trans v)
    exact (h.spectra n).transport P.restriction P.links.recognition a
  · intro i j ne A B p q
    exact (h.distinct ne).change_coordinates P.links.recognition
      ((e i).symm.trans p) ((e j).symm.trans q)

end Brunnian
