import SurfaceConcordance.EightQiaoSum

/-! Regroup the signed point sum by reversal orbits of full product labels. -/
noncomputable section
namespace SurfaceConcordance.Qiao.Full
open Geometric Raised Filter Topology Manifold Set
open scoped Manifold ContDiff Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

private theorem orderedFinite {M Y : Type*} (A : M → Y) [Finite (UnorderedDouble A)] :
    Finite (OrderedDouble A) := by
  let h : UnorderedDouble A × Bool → OrderedDouble A := fun p =>
    if p.2 then p.1.out.swap else p.1.out
  apply Finite.of_surjective h
  intro r
  have eq := forgetOrder_eq_iff _ _ |>.mp (Quotient.out_eq (forgetOrder r))
  rcases eq with e|e
  · exact ⟨(forgetOrder r,false),e⟩
  · exact ⟨(forgetOrder r,true),e⟩

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
  [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
  [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
  [T2Space S] [T2Space X] [SecondCountableTopology S] [SecondCountableTopology X]
  [CompactSpace S] [CompactSpace X] [ConnectedSpace S] [ConnectedSpace X]
  {f g : C(S,X)} (F : Track (flat f) (flat g))
  (o : OrientedAtlas 2 S) (w : OrientedAtlas 4 X)
  (s : S) {x : X} (b : Path x (f s))

abbrev orderedFiber (i : SignedTarget.Index (pointedSubgroup (coverFor s b).projection (coverFor s b).point)) :=
  {r : OrderedDouble F.map // orderedIndex F s b r = i}

abbrev unorderedFiber (i : SignedTarget.Index (pointedSubgroup (coverFor s b).projection (coverFor s b).point)) :=
  {u : UnorderedDouble F.map // ∃ r, forgetOrder r = u ∧ orderedIndex F s b r = i}

def fiberSigned [Finite (UnorderedDouble F.map)] (i : SignedTarget.Index (pointedSubgroup (coverFor s b).projection (coverFor s b).point)) : ℤ :=
  letI := orderedFinite F.map
  letI := Fintype.ofFinite (orderedFiber F s b i)
  ∑ r : orderedFiber F s b i, sign F o w r.1

private abbrev labelGroup := pointedSubgroup (coverFor s b).projection (coverFor s b).point
local notation "J" => labelGroup s b
local notation "Idx" => SignedTarget.Index J

private def orbitPair {G : Type*} [Group G] (H : Subgroup G) (i : SignedTarget.Index H) :
    Finset (SignedTarget.Index H) := {i,SignedTarget.reverse H i}

private theorem orbitPair_reverse {G : Type*} [Group G] (H : Subgroup G) (i : SignedTarget.Index H) :
    orbitPair H (SignedTarget.reverse H i) = orbitPair H i := by
  simp only [orbitPair,SignedTarget.reverse_reverse,Finset.pair_comm]

private def orbitKey : UnorderedDouble F.map → Finset Idx :=
  Quotient.lift (fun r => orbitPair J (orderedIndex F s b r)) (by
    intro r q
    rintro (rfl|rfl)
    · rfl
    · rw [index_swap,orbitPair_reverse])

private theorem memFiber (i : Idx) (u : UnorderedDouble F.map) :
    (∃ r, forgetOrder r = u ∧ orderedIndex F s b r = i) ↔ orbitKey F s b u = orbitPair J i := by
  constructor
  · rintro ⟨r,rfl,rfl⟩; rfl
  · refine Quotient.inductionOn u ?_
    intro r (h : orbitPair J (orderedIndex F s b r) = orbitPair J i)
    have hi : i ∈ orbitPair J (orderedIndex F s b r) := h ▸ Finset.mem_insert_self i _
    rcases Finset.mem_insert.mp hi with e|e
    · exact ⟨r,rfl,e.symm⟩
    · exact ⟨r.swap,Quotient.sound (Or.inr rfl), (index_swap F s b r).trans (Finset.mem_singleton.mp e).symm⟩

private def asymEquiv (i : Idx) (h : SignedTarget.reverse J i ≠ i) :
    orderedFiber F s b i ≃ unorderedFiber F s b i :=
  Equiv.ofBijective (fun r => ⟨forgetOrder r.val, r.val,rfl,r.property⟩) (by
    constructor
    · rintro ⟨a,ha⟩ ⟨r,hr⟩ eq
      obtain same|sw := (forgetOrder_eq_iff a r).mp (congrArg Subtype.val eq)
      · exact Subtype.ext same
      · exfalso
        apply h
        rw [← ha, ← index_swap F s b a, sw,hr,ha]
    · rintro ⟨u,q,e,eq⟩
      exact ⟨⟨q,eq⟩,Subtype.ext e⟩)

private theorem asymSum [Finite (UnorderedDouble F.map)] (i : Idx) (h : SignedTarget.reverse J i ≠ i) :
    letI := Fintype.ofFinite (unorderedFiber F s b i)
    (∑ u : unorderedFiber F s b i, point F o w s b u.val) =
      fiberSigned F o w s b i • SignedTarget.basisClass J i := by
  letI := orderedFinite F.map
  letI := Fintype.ofFinite (orderedFiber F s b i)
  letI := Fintype.ofFinite (unorderedFiber F s b i)
  rw [← (asymEquiv F s b i h).sum_comp (fun u => point F o w s b u.val)]
  unfold fiberSigned
  change _ = zmultiplesHom _ (SignedTarget.basisClass J i) (∑ r : orderedFiber F s b i, sign F o w r.val)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro r _
  change sign F o w r.val • SignedTarget.basisClass J (orderedIndex F s b r.val) = _
  rw [r.property,zmultiplesHom_apply]

private theorem symSum [Finite (UnorderedDouble F.map)] (i : Idx) (h : SignedTarget.reverse J i = i)
    (tr : ∀ r, HeightSigns.frameVolume (frame F o w r) ≠ 0) :
    letI := Fintype.ofFinite (unorderedFiber F s b i)
    (∑ u : unorderedFiber F s b i, point F o w s b u.val) =
      Nat.card (unorderedFiber F s b i) • SignedTarget.basisClass J i := by
  letI := Fintype.ofFinite (unorderedFiber F s b i)
  have neg : - SignedTarget.basisClass J i = SignedTarget.basisClass J i := by
    rw [← SignedTarget.basisClass_reverse,h]
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  rintro ⟨u,r,e,eq⟩ _
  subst u
  change sign F o w r • SignedTarget.basisClass J (orderedIndex F s b r) = _
  rw [eq]
  rcases sign_value F o w r (tr r) with pos|n
  · simp [pos]
  · simp [n,neg]

private theorem parity_smul {A : Type*} [AddCommGroup A] (a : A) (h : -a = a)
    {n m : ℕ} (eq : (n : ZMod 2) = m) : n • a = m • a := by
  have two : zmultiplesHom A a (2 : ℕ) = 0 := by
    change (2:ℤ) • a = 0
    rw [show (2:ℤ) = 1+1 by decide,add_zsmul,one_zsmul]
    simpa only [h] using (neg_add_cancel a)
  let ψ := ZMod.lift 2 ⟨zmultiplesHom A a,two⟩
  have e (k : ℕ) : ψ (k : ZMod 2) = k • a := by
    simpa only [ψ,Int.cast_natCast,zmultiplesHom_apply,natCast_zsmul] using
      (ZMod.lift_coe 2 ⟨zmultiplesHom A a,two⟩ (k : ℤ))
  rw [← e n,← e m,eq]

private def block [Finite (UnorderedDouble F.map)] (k : Finset Idx) :=
  letI := Fintype.ofFinite (UnorderedDouble F.map)
  ∑ u ∈ Finset.univ.filter (fun u => orbitKey F s b u = k), point F o w s b u

private theorem block_eq [Finite (UnorderedDouble F.map)] (i : Idx) :
    letI := Fintype.ofFinite (unorderedFiber F s b i)
    block F o w s b (orbitPair J i) = ∑ u : unorderedFiber F s b i, point F o w s b u.val := by
  letI := Fintype.ofFinite (UnorderedDouble F.map)
  letI := Fintype.ofFinite (unorderedFiber F s b i)
  unfold block
  apply Finset.sum_subtype
  intro u
  simp [memFiber F s b i u]

private theorem unitBlock [Finite (UnorderedDouble F.map)] :
    block F o w s b (orbitPair J (SignedTarget.unitIndex J)) = 0 := by
  rw [block_eq]
  apply Finset.sum_eq_zero
  rintro ⟨u,r,e,eq⟩ _
  subst u
  change sign F o w r • SignedTarget.basisClass J (orderedIndex F s b r) = 0
  rw [eq,SignedTarget.basisClass_unit,zsmul_zero]

private theorem block_nonorbit [Finite (UnorderedDouble F.map)] (k : Finset Idx)
    (h : ¬ ∃ i, orbitPair J i = k) : block F o w s b k = 0 := by
  unfold block
  apply Finset.sum_eq_zero
  intro u hu
  have e := (Finset.mem_filter.mp hu).2
  induction u using Quotient.inductionOn with
  | _ r => exact False.elim (h ⟨_,e⟩)

private theorem regroup [Finite (UnorderedDouble F.map)] (ks : Finset (Finset Idx))
    (sub : ∀ u, orbitKey F s b u ∈ ks) :
    mu F o w s b = (coverFor s b).signedEquiv (∑ k ∈ ks, block F o w s b k) := by
  letI := Fintype.ofFinite (UnorderedDouble F.map)
  apply congrArg (coverFor s b).signedEquiv
  exact (Finset.sum_fiberwise_of_maps_to (s:=Finset.univ) (t:=ks) (g:=orbitKey F s b)
    (fun u _ => sub u) (point F o w s b)).symm

/-- Oriented counts on two-element reversal orbits and unordered parities
on singleton nonidentity orbits determine the full signed invariant. -/
theorem mu_of_fibers (T : Track (flat f) (flat g))
    [Finite (UnorderedDouble F.map)] [Finite (UnorderedDouble T.map)]
    (trF : ∀ r, HeightSigns.frameVolume (frame F o w r) ≠ 0)
    (trT : ∀ r, HeightSigns.frameVolume (frame T o w r) ≠ 0)
    (signed_eq : ∀ i : Idx, i ≠ SignedTarget.unitIndex J → SignedTarget.reverse J i ≠ i →
      fiberSigned F o w s b i = fiberSigned T o w s b i)
    (parity_eq : ∀ i : Idx, i ≠ SignedTarget.unitIndex J → SignedTarget.reverse J i = i →
      (Nat.card (unorderedFiber F s b i) : ZMod 2) = Nat.card (unorderedFiber T s b i)) :
    mu F o w s b = mu T o w s b := by
  letI := Fintype.ofFinite (UnorderedDouble F.map)
  letI := Fintype.ofFinite (UnorderedDouble T.map)
  let ks := Finset.univ.image (orbitKey F s b) ∪ Finset.univ.image (orbitKey T s b)
  rw [regroup F o w s b ks (fun u => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ u))),
      regroup T o w s b ks (fun u => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ u)))]
  apply congrArg (coverFor s b).signedEquiv
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : ∃ i, orbitPair J i = k
  · obtain ⟨i,rfl⟩ := hk
    by_cases hu : i = SignedTarget.unitIndex J
    · subst i; rw [unitBlock,unitBlock]
    rw [block_eq,block_eq]
    by_cases hs : SignedTarget.reverse J i = i
    · rw [symSum F o w s b i hs trF,symSum T o w s b i hs trT]
      apply parity_smul _ _ (parity_eq i hu hs)
      rw [← SignedTarget.basisClass_reverse,hs]
    · rw [asymSum F o w s b i hs,asymSum T o w s b i hs,signed_eq i hu hs]
  · rw [block_nonorbit F o w s b k hk,block_nonorbit T o w s b k hk]

end SurfaceConcordance.Qiao.Full
