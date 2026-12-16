module

public import Brunnian.Partner.Ball

/-!
# Packing two blocks of coordinates into the ambient model

The coordinate permutation can put the half-space coordinate first,
irrespective of the order of factors. All chart changes below are local
smooth extensions on actual subsets.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Packing

open Set Function
open scoped ContDiff

def left := Partner.selectPlane
def right (m : ℕ) (x : V) : V := fun i =>
  if h : m+i.val < 10 then x ⟨m+i.val,h⟩ else 0
def pair (m : ℕ) (x y : V) : V := fun i =>
  if i.val < m then x i else y ⟨i.val-m,by omega⟩
def prod (m : ℕ) (X Y : Region) : Region := {z | left m z ∈ X ∧ right m z ∈ Y}

variable {X Y A B U W : Region} {m n k : ℕ} {x y z : V}

theorem left_smooth (m : ℕ) : ContDiff ℝ ∞ (left m) := Partner.selectPlane_smooth m

theorem right_smooth (m : ℕ) : ContDiff ℝ ∞ (right m) := by
  apply contDiff_pi.mpr
  intro i
  unfold right
  split_ifs <;> fun_prop

theorem pair_smooth (m : ℕ) : ContDiff ℝ ∞ (fun z : V × V => pair m z.1 z.2) := by
  apply contDiff_pi.mpr
  intro i
  unfold pair
  split_ifs <;> fun_prop

theorem unpack (m : ℕ) (z : V) : pair m (left m z) (right m z) = z := by
  funext i
  unfold pair right left Partner.selectPlane
  by_cases h : i.val < m
  · simp [h]
  · simp only [h,↓reduceIte,show m+(i.val-m) < 10 by omega]
    apply congrArg z
    ext
    simp
    omega

theorem fst_pair (hx : x ∈ plane m) : left m (pair m x y) = x := by
  funext i
  by_cases h : i.val < m
  · simp [left,Partner.selectPlane,pair,h]
  · simp [left,Partner.selectPlane,h,hx i (le_of_not_gt h)]

theorem snd_pair (hy : y ∈ plane n) (h : m+n ≤ 10) : right m (pair m x y) = y := by
  funext i
  unfold right
  split
  · simp [pair]
  · exact (hy i (by omega)).symm

theorem fst_plane (m : ℕ) (x : V) : left m x ∈ plane m := Partner.selectPlane_mem m x

theorem snd_plane (hx : x ∈ plane (m+n)) : right m x ∈ plane n := by
  intro i hi
  unfold right
  split
  · exact hx _ (by simp; omega)
  · rfl

theorem pair_plane (hy : y ∈ plane n) : pair m x y ∈ plane (m+n) := by
  intro i hi
  unfold pair
  split
  · omega
  · exact hy _ (by simp; omega)

theorem prod_planes (m n : ℕ) : prod m (plane m) (plane n) = plane (m+n) := by
  ext x
  exact ⟨fun h => (unpack m x) ▸ pair_plane h.2,fun h => ⟨fst_plane _ _,snd_plane h⟩⟩

theorem prod_half (hm : 1 ≤ m) (n : ℕ) :
    prod m (half m) (plane n) = half (m+n) := by
  ext x
  have e : left m x 0 = x 0 := by simp [left,Partner.selectPlane,show 0 < m by omega]
  exact ⟨fun h => ⟨(prod_planes _ _).le ⟨h.1.1,h.2⟩,e ▸ h.1.2⟩,
    fun h => ⟨⟨fst_plane _ _,e.symm ▸ h.2⟩,snd_plane h.1⟩⟩

theorem prod_open (m : ℕ) (hu : IsOpen U) (hw : IsOpen W) : IsOpen (prod m U W) :=
  (hu.preimage (left_smooth _).continuous).inter (hw.preimage (right_smooth _).continuous)

theorem prod_inter (m : ℕ) (X Y U W : Region) :
    prod m (X ∩ U) (Y ∩ W) = prod m X Y ∩ prod m U W := by
  ext z
  exact ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩,
    fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩⟩

theorem prod_image (h : m+n ≤ 10) (ha : X ⊆ plane m) (hb : Y ⊆ plane n) :
    (fun z : V × V => pair m z.1 z.2) '' (X ×ˢ Y) = prod m X Y := by
  ext z
  constructor
  · rintro ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
    exact ⟨by rw [fst_pair (ha hx)]; exact hx, by rw [snd_pair (hb hy) h]; exact hy⟩
  · intro hz
    exact ⟨(left m z,right m z),hz,unpack _ _⟩

theorem prod_connected (h : m+n ≤ 10) (ha : X ⊆ plane m) (hb : Y ⊆ plane n)
    (hx : IsPathConnected X) (hy : IsPathConnected Y) : IsPathConnected (prod m X Y) := by
  rw [← prod_image h ha hb]
  exact (hx.prod hy).image (pair_smooth _).continuous

def change (m k : ℕ) (f g : V → V) (z : V) := pair k (f (left m z)) (g (right m z))
def swap (m k : ℕ) (z : V) := pair k (right m z) (left m z)

theorem combine {f g : V → V} (k : ℕ) (hf : SmoothOn f X) (hg : SmoothOn g X) :
    SmoothOn (fun z => pair k (f z) (g z)) X := by
  have hall := SmoothOn.of_contDiff (s := univ) (pair_smooth k)
  apply hall.comp _ (mapsTo_univ (fun z => (f z,g z)) X)
  intro x hx
  obtain ⟨U,hu,hxU,i,hi,ei⟩ := hf x hx
  obtain ⟨W,hw,hxW,j,hj,ej⟩ := hg x hx
  refine ⟨U ∩ W,hu.inter hw,⟨hxU,hxW⟩,fun y => (i y,j y),
    (hi.mono inter_subset_left).prodMk (hj.mono inter_subset_right),?_⟩
  intro y hy
  exact Prod.ext (ei ⟨hy.1,hy.2.1⟩) (ej ⟨hy.1,hy.2.2⟩)

theorem smooth_change {f g : V → V} (m k : ℕ) (hf : SmoothOn f X) (hg : SmoothOn g Y) :
    SmoothOn (change m k f g) (prod m X Y) :=
  combine k (hf.comp (.of_contDiff (left_smooth m)) (fun _ h => h.1))
    (hg.comp (.of_contDiff (right_smooth m)) (fun _ h => h.2))

theorem change_diff {j : ℕ} {f g : V → V} (h : m+n ≤ 10) (h' : k+j ≤ 10)
    (ha : X ⊆ plane m) (hb : Y ⊆ plane n) (hc : A ⊆ plane k) (hd : B ⊆ plane j)
    (hf : IsDiff f X A) (hg : IsDiff g Y B) :
    IsDiff (change m k f g) (prod m X Y) (prod k A B) := by
  obtain ⟨r,hr,lr,rr⟩ := hf.inverse_exists
  obtain ⟨s,hs,ls,rs⟩ := hg.inverse_exists
  have p : MapsTo (change m k f g) (prod m X Y) (prod k A B) := by
    intro z hz
    have h₁ := hf.maps hz.1
    have h₂ := hg.maps hz.2
    exact ⟨by rw [change,fst_pair (hc h₁)]; exact h₁,
      by rw [change,snd_pair (hd h₂) h']; exact h₂⟩
  refine ⟨⟨p,smooth_change _ _ hf.smooth hg.smooth,change k m r s,?_,
    (smooth_change k m hr.smooth hs.smooth).mono p.image_subset⟩,?_⟩
  · intro z hz
    rw [change,change,fst_pair (hc (hf.maps hz.1)),snd_pair (hd (hg.maps hz.2)) h',
      lr hz.1,ls hz.2,unpack]
  · intro z hz
    have h₁ := hr.maps hz.1
    have h₂ := hs.maps hz.2
    refine ⟨pair m (r (left k z)) (s (right k z)),⟨?_,?_⟩,?_⟩
    · rw [fst_pair (ha h₁)]; exact h₁
    · rw [snd_pair (hb h₂) h]; exact h₂
    · rw [change,fst_pair (ha h₁),snd_pair (hb h₂) h,rr hz.1,rs hz.2,unpack]

theorem swap_diff (h : m+n ≤ 10) (ha : X ⊆ plane m) (hb : Y ⊆ plane n) :
    IsDiff (swap m n) (prod m X Y) (prod n Y X) := by
  have h' : n+m ≤ 10 := by omega
  have sm (m n : ℕ) (S : Region) : SmoothOn (swap m n) S :=
    combine n (.of_contDiff (right_smooth m)) (.of_contDiff (left_smooth m))
  refine ⟨⟨?_,sm _ _ _,swap n m,?_,sm _ _ _⟩,?_⟩
  · intro z hz
    exact ⟨by rw [swap,fst_pair (hb hz.2)]; exact hz.2,
      by rw [swap,snd_pair (ha hz.1) h']; exact hz.1⟩
  · intro z hz
    rw [swap,swap,snd_pair (ha hz.1) h',fst_pair (hb hz.2),unpack]
  · intro z hz
    refine ⟨swap n m z,⟨?_,?_⟩,?_⟩
    · rw [swap,fst_pair (ha hz.2)]; exact hz.2
    · rw [swap,snd_pair (hb hz.1) h]; exact hz.1
    · rw [swap,swap,snd_pair (hb hz.1) h,fst_pair (ha hz.2),unpack]

end Brunnian.Packing
