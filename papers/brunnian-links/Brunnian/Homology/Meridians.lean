module

public import Brunnian.Homology.Integral
public import Brunnian.Cyclic.Meridians

/-!
# Meridians defined by singular homology of the boundary

A meridian is the image of either generator of the integral first homology
of the product face. This definition uses neither a chosen path nor a
map from a free group. It agrees up to sign with the based definition.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Function Set Multiplicative

variable {M N : Four} {A : Body 3} {u : V → V} {x : M.π} {v : M.H₁}

def FirstHurewicz.generator (H : FirstHurewicz) (e : Zed ≃* A.π) :
    Zed ≃* Multiplicative A.H₁ :=
  (Group.Abelianization.equivOfComm.trans e.abelianizationCongr).trans (H.iso A)

def FaceGenerator (M : Four) (u : V → V) (v : M.H₁) : Prop :=
  ∃ (A : Body 3) (j : Emb A M) (e : ℤ ≃+ A.H₁), A.pts = seam ∧ EqOn j.f u seam ∧
    j.integral (e 1) = v

theorem Meridian.face_generator (h : Meridian M u x) (H : FirstHurewicz) :
    FaceGenerator M u (H.iso M (Group.Abelianization.of x)).toAdd := by
  obtain ⟨A,j,e,ha,hj,rfl⟩ := h
  exact ⟨A,j,AddEquiv.toMultiplicative.symm (H.generator e),ha,hj,
    H.map j (Group.Abelianization.of (e zGen))⟩

theorem FaceGenerator.signed (h : FaceGenerator M u v) (m : Meridian M u x)
    (H : FirstHurewicz) :
    Signed (ofAdd v) (H.iso M (Group.Abelianization.of x)) := by
  obtain ⟨A,j,g,ha,hj,rfl⟩ := h
  have z : Nonempty (Zed ≃* A.π) := by
    obtain ⟨B,_,e,hb,_⟩ := m
    let t := Emb.incl B A (hb.trans ha.symm).le
    have ht : IsDiff t.f B.pts A.pts := by
      change IsDiff id B.pts A.pts
      rw [ha,hb]
      exact .id _
    exact ⟨e.trans (t.equiv (t.bijective ht))⟩
  obtain ⟨e⟩ := z
  have k : Meridian M u (j.π (e zGen)) := ⟨A,j,e,ha,hj,rfl⟩
  have s := (cyclic_sign (AddEquiv.toMultiplicative g) (H.generator e)).map
    (AddMonoidHom.toMultiplicative j.integral)
  have eq : ofAdd (j.integral ((H.generator e) zGen).toAdd) =
      H.iso M (Group.Abelianization.of (j.π (e zGen))) :=
    congrArg ofAdd (H.map j (Group.Abelianization.of (e zGen)))
  change Signed (ofAdd (j.integral (g 1))) (ofAdd (j.integral ((H.generator e) zGen).toAdd)) at s
  rw [eq] at s
  exact s.trans ((k.homology_signed m).map (H.iso M))

namespace Integral

variable {m : ℕ} {p : Fin m → ℕ} {a : Fin m → V → V} {b : FreeGroup (Fin m) ≃* M.π}

def divisors (v : Fin m → M.H₁) (p : Fin m → ℕ) : Set (Set M.H₁ × ℕ) :=
  {z | 2 ≤ z.2 ∧ ∃ i, z.1 = signed (v i) ∧ z.2 ∣ p i}

theorem calculate (H : FirstHurewicz) (h : ExactSpectrum M b p) (v : Fin m → M.H₁)
    (hs : ∀ i, Signed (ofAdd (v i)) (H.iso M (homologyBasis b i))) :
    cyclic H M = divisors v p := by
  ext ⟨s,d⟩
  constructor
  · rintro ⟨w,rfl,hw⟩
    obtain ⟨hd,i,hi,hdiv⟩ := (h.detect_iff _ _).mp hw
    have hm := hi.map (H.iso M)
    rw [MulEquiv.apply_symm_apply] at hm
    exact ⟨hd,i,signed_eq_iff.mpr (hm.trans (hs i).symm),hdiv⟩
  · rintro ⟨hd,i,rfl,hdiv⟩
    refine ⟨v i,rfl,(h.detect_iff _ _).mpr ⟨hd,i,?_,hdiv⟩⟩
    have e := (hs i).map (H.iso M).symm
    rwa [MulEquiv.symm_apply_apply] at e

structure Formula (H : FirstHurewicz) (M : Four) (a : Fin m → V → V) (p : Fin m → ℕ) :
    Prop where
  generators : ∃ v : Fin m → M.H₁, ∀ i, FaceGenerator M (a i) (v i)
  calculate : ∀ v : Fin m → M.H₁, (∀ i, FaceGenerator M (a i) (v i)) →
    cyclic H M = divisors v p

theorem formula (H : FirstHurewicz) (h : MeridianFormula M a p) : Formula H M a p := by
  obtain ⟨b,hb,hx⟩ := h.1
  exact ⟨⟨fun i => (H.iso M (homologyBasis b i)).toAdd,fun i => (hb i).face_generator H⟩,
    fun v hv => calculate H hx v (fun i => (hv i).signed (hb i) H)⟩

end Integral
end Brunnian
