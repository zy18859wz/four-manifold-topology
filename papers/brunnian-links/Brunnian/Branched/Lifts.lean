module

public import Brunnian.Branched.Whiskers

/-!
# Complete families of lifts

One lift on each sheet is enough. Uniqueness of a lift from a connected
source makes the images disjoint, and a comparison with the cardinality
of a fiber gives the full inverse image. The based version also records
the conjugating words in the base group.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function Multiplicative CoverGroups

namespace Branched

structure Lifts (d : ℕ) (q : V → V) (A X : Region) (a : V → V) (l : ZMod d → V → V) :
    Prop where
  emb : ∀ j, IsEmb (l j) A X
  project : ∀ j, EqOn (q ∘ l j) a A
  disjoint : Pairwise (fun j k => Disjoint (l j '' A) (l k '' A))
  full : ∀ x ∈ X, q x ∈ a '' A ↔ ∃ j, x ∈ l j '' A

variable {A X Y S : Region} {q a : V → V} {d : ℕ} {l : ZMod d → V → V}

theorem Lifts.parts (h : Lifts d q A X a l) (ha : InjOn a A) (hs : S ⊆ A)
    {x : V} (hx : x ∈ X) : q x ∈ a '' S ↔ ∃ j, x ∈ l j '' S := by
  constructor
  · rintro ⟨z,hz,e⟩
    obtain ⟨j,y,hy,rfl⟩ := (h.full _ hx).mp ⟨z,hs hz,e⟩
    have he : a z = a y := e.trans (h.project j hy)
    exact ⟨j,z,hz,congrArg (l j) (ha (hs hz) hy he)⟩
  · rintro ⟨j,z,hz,rfl⟩
    exact ⟨z,hz,(h.project j (hs hz)).symm⟩

theorem Lifts.permute (h : Lifts d q A X a l) (e : ZMod d ≃ ZMod d) :
    Lifts d q A X a (fun j => l (e j)) := by
  refine ⟨fun j => h.emb _,fun j => h.project _,fun _ _ hjk => h.disjoint (e.injective.ne hjk),
    fun x hx => (h.full _ hx).trans ?_⟩
  exact ⟨fun ⟨j,hj⟩ => ⟨e.symm j,by rw [e.apply_symm_apply]; exact hj⟩,
    fun ⟨j,hj⟩ => ⟨_,hj⟩⟩

theorem Lifts.complete [NeZero d] (h : SmoothCoverOn d q X Y)
    (hA : IsPreconnected A) (ha : IsEmb a A Y) (hl : ∀ j, IsEmb (l j) A X)
    (he : ∀ j, EqOn (q ∘ l j) a A) {x₀ : V} (h₀ : x₀ ∈ A)
    (hi : Injective (fun j => l j x₀)) : Lifts d q A X a l := by
  have inj (z : V) (hz : z ∈ A) : Injective (fun j => l j z) := by
    intro j k e
    exact hi (h.unique hA (hl j).maps (hl k).maps (hl j).smooth.continuousOn
      (hl k).smooth.continuousOn ((he j).trans (he k).symm) hz e h₀)
  refine ⟨hl,he,?_,fun x hx => ?_⟩
  · intro j k hjk
    refine disjoint_left.mpr ?_
    rintro _ ⟨z,hz,rfl⟩ ⟨y,hy,e⟩
    have e' : a y = a z := (he k hy).symm.trans ((congrArg q e).trans (he j hz))
    have h' := ha.inj hy hz e'
    subst y
    exact hjk (inj z hz e.symm)
  · constructor
    · rintro ⟨z,hz,heq⟩
      let f : ZMod d → FiberOn q X (a z) :=
        fun j => ⟨⟨l j z,(hl j).maps hz⟩,he j hz⟩
      have hf : Injective f :=
        fun _ _ e => inj z hz (congrArg (fun y : FiberOn q X (a z) => y.val.val) e)
      let := (h.degree _ (ha.maps hz)).1
      have hb := (Nat.bijective_iff_injective_and_card f).mpr
        ⟨hf,by rw [Nat.card_eq_fintype_card,ZMod.card,(h.degree _ (ha.maps hz)).2]⟩
      obtain ⟨j,hj⟩ := hb.2 ⟨⟨x,hx⟩,heq.symm⟩
      exact ⟨j,z,hz,congrArg (fun y : FiberOn q X (a z) => y.val.val) hj⟩
    · rintro ⟨j,z,hz,rfl⟩
      exact ⟨z,hz,(he j hz).symm⟩

variable {n : ℕ} {T : Body n} {M N : Four}

theorem simple_family [NeZero d] (C : SimpleLift) (h : SmoothCoverOn d q M.pts N.pts)
    (hT : Subsingleton T.π) (ha : IsEmb a T.pts N.pts) :
    ∃ l, Lifts d q T.pts M.pts a l := by
  have hm := ha.maps T.base.property
  let := (h.degree _ hm).1
  let := Fintype.ofFinite (FiberOn q M.pts (a T.base))
  let e : ZMod d ≃ FiberOn q M.pts (a T.base) := Fintype.equivOfCardEq (by
    rw [ZMod.card,← Nat.card_eq_fintype_card,(h.degree _ hm).2])
  choose l hl he hb using fun j => C h hT ha _ (e j).val.property (e j).property
  exact ⟨l,Lifts.complete h T.isConnected.isPreconnected ha hl he T.base.property
    (fun j k eq => e.injective (Subtype.ext (Subtype.ext ((hb j).symm.trans (eq.trans (hb k))))))⟩

theorem based_family [NeZero d] (C : WhiskerLift) (p : Cover M N) (hp : p.Degree d)
    {χ : N.π →* CyclicGroup d} (hr : p.π.range = χ.ker)
    {y : N.π} (hy : χ y = ofAdd 1) (a : Emb T N) (ha : ∀ x, χ (a.π x) = 1) :
    ∃ l : ZMod d → Emb T M, Lifts d p.f T.pts M.pts a.f (fun j => (l j).f) ∧
      ∀ j x, p.π ((l j).π x) = y ^ j.val * a.π x * (y ^ j.val)⁻¹ := by
  have hn : p.π.range.Normal := hr.symm ▸ inferInstanceAs χ.ker.Normal
  obtain ⟨b,hb,hb'⟩ := C p hn a (by
    rw [hr]
    rintro _ ⟨x,rfl⟩
    exact MonoidHom.mem_ker.mpr (ha x))
  let l (j : ZMod d) := b (y ^ j.val)
  refine ⟨l,Lifts.complete (SmoothCoverOn.of_cover p hp) T.isConnected.isPreconnected
    a.emb (fun j => (l j).emb) (fun j => (hb _).1) T.base.property ?_,fun j => (hb _).2⟩
  intro j k he
  have h := (hb' (y ^ j.val) (y ^ k.val)).mp he
  rw [hr,MonoidHom.mem_ker,map_mul,map_inv,character_pow hy,character_pow hy,
    ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,mul_inv_eq_one] at h
  exact ofAdd.injective h

end Branched

namespace BranchedLink

variable {ι : Type} [DecidableEq ι] {D : LinkData ι} {b : FreeGroup ι ≃* D.X.π}
    {i : ι} {d : ℕ} [NeZero d] (B : BranchedLink D b i d)

/-- Lift a disjointly embedded submanifold with trivial monodromy.
The basings use the powers of the designated meridian. -/
theorem lift_family {n : ℕ} {A : Body n} (a : Emb A D.X)
    (h : ∀ x, character i d (b.symm (a.π x)) = 1) :
    ∃ l : ZMod d → Emb A B.F.X,
      Branched.Lifts d B.q A.pts B.F.X.pts a.f (fun j => (l j).f) ∧
      ∀ j x, B.p.π ((l j).π x) = b (sheetLoop i d (b.symm (a.π x)) (h x) j).val := by
  have hy : ((character i d).comp b.symm.toMonoidHom) (b (FreeGroup.of i)) = ofAdd 1 := by
    simp
  obtain ⟨l,hl,he⟩ := Branched.based_family Branched.whiskerLift B.p B.degree B.range hy a h
  rw [B.pMap] at hl
  refine ⟨l,hl,fun j x => ?_⟩
  rw [he]
  simp [sheetLoop]

end BranchedLink
end Brunnian
