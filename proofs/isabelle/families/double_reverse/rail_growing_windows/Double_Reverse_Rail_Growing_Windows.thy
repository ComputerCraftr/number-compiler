theory Double_Reverse_Rail_Growing_Windows
  imports Double_Reverse_Rail_Growing_Prefix.Double_Reverse_Rail_Growing_Prefix
    Double_Reverse_Seed37_Five_Windows.Double_Reverse_Seed37_Five_Windows
begin

text \<open>The growing image uses the actual preceding prefix digit for its
first window. Later windows join adjacent source windows. Growth crops the
last output cell, so this step does not inspect a free far exterior.\<close>

definition rail_coupled_growing_bucket ::
  "nat list \<Rightarrow> (nat \<Rightarrow> nat list list) \<Rightarrow> nat \<Rightarrow> nat list list" where
  "rail_coupled_growing_bucket prefix buckets i =
    (if i = 0 then map (\<lambda>v. aperture_carry (last prefix) (hd v) #
      take 4 (aperture_row v 0 True)) (buckets 0)
     else rail_five_pair_list 2 (buckets (i-1)) (buckets i))"

lemma rail_growing_later_window:
  assumes dec: "reflected_decimal w" and cut: "0 < cut"
    and fit: "cut+i+6 \<le> length w"
    and growing: "length (reflected_physical_word 2 w) = Suc (length w)"
  shows "seed37_five_window (rev (reflected_physical_word 2 w)) (Suc (cut+i)) =
    aperture_row (seed37_five_window w (cut+i))
      (seed37_five_window w (Suc (cut+i)) ! 4) True"
proof -
  let ?n = "cut+i+6"
  let ?source = "take ?n w"
  let ?row = "aperture_row ?source 0 True"
  have positive: "0 < ?n" using cut by arith
  have prefix: "take ?n (rev (reflected_physical_word 2 w)) =
      1 # take (?n-1) ?row"
    by (rule rail_growing_prefix[OF dec positive fit growing])
  have room: "cut+i+5 \<le> ?n-1" by arith
  have crop_room: "5 \<le> ?n - Suc (cut+i)" by arith
  have cropped: "seed37_five_window (rev (reflected_physical_word 2 w)) (Suc (cut+i)) =
      seed37_five_window (take ?n (rev (reflected_physical_word 2 w))) (Suc (cut+i))"
    by (simp add: seed37_five_window_def drop_take min.absorb1[OF crop_room])
  have view: "seed37_five_window (rev (reflected_physical_word 2 w)) (Suc (cut+i)) =
      seed37_five_window ?row (cut+i)"
    using cropped prefix room by (simp add: seed37_five_window_def drop_take min.absorb1)
  have fit_source: "cut+i+6 \<le> length ?source" using fit by simp
  have joined: "seed37_five_window ?row (cut+i) =
      aperture_row (seed37_five_window ?source (cut+i))
        (seed37_five_window ?source (Suc (cut+i)) ! 4) True"
    by (rule seed37_right_overlap_image[OF fit_source])
  have first: "seed37_five_window ?source (cut+i) = seed37_five_window w (cut+i)"
    by (simp add: seed37_five_window_def drop_take min.absorb1)
  have second: "seed37_five_window ?source (Suc (cut+i)) = seed37_five_window w (Suc (cut+i))"
    by (simp add: seed37_five_window_def drop_take min.absorb1)
  show ?thesis using view joined first second by simp
qed

lemma rail_coupled_growing_right:
  assumes dec: "reflected_decimal w" and positive: "0 < cut" "0 < count"
    and room: "cut+count+4 \<le> length w"
    and growing: "length (reflected_physical_word 2 w) = Suc (length w)"
    and entry: "rail_coupled cut count buckets prefix w"
  shows "rail_coupled cut count (rail_coupled_growing_bucket prefix buckets)
    (1 # take (cut-1) (aperture_row prefix 0 True))
    (rev (reflected_physical_word 2 w))"
proof -
  have prefix: "prefix = take cut w" and member:
    "\<And>i. i < count \<Longrightarrow> seed37_five_window w (cut+i) \<in> set (buckets i)"
    using entry unfolding rail_coupled_def by auto
  have cut_room: "cut \<le> length w" using room by arith
  have prefix_step: "take cut (rev (reflected_physical_word 2 w)) =
      1 # take (cut-1) (aperture_row prefix 0 True)"
    using rail_growing_prefix[OF dec positive(1) cut_room growing] prefix by simp
  have image: "seed37_five_window (rev (reflected_physical_word 2 w)) (cut+i) \<in>
      set (rail_coupled_growing_bucket prefix buckets i)" if ix: "i < count" for i
  proof (cases i)
    case 0
    have fit: "cut+5 \<le> length w" using room positive by arith
    have physical: "seed37_five_window (rev (reflected_physical_word 2 w)) cut =
        aperture_carry (last prefix) (hd (seed37_five_window w cut)) #
          take 4 (aperture_row (seed37_five_window w cut) 0 True)"
      by (rule rail_growing_first_window[OF dec positive(1) fit growing prefix])
    show ?thesis using physical member[of 0] positive 0
      by (auto simp: rail_coupled_growing_bucket_def)
  next
    case (Suc j)
    have left_ix: "j < count" and right_ix: "Suc j < count" using ix Suc by arith+
    have fit: "cut+j+6 \<le> length w" using room ix Suc by arith
    let ?u = "seed37_five_window w (cut+j)"
    let ?v = "seed37_five_window w (Suc (cut+j))"
    have left: "?u \<in> set (buckets j)" by (rule member[OF left_ix])
    have right: "?v \<in> set (buckets (Suc j))"
      using member[OF right_ix] by (simp only: add_Suc_right)
    have overlap: "tl ?u = take 4 ?v" by (rule rail_five_windows_overlap)
    have joined: "aperture_row ?u (?v ! 4) True \<in>
        set (rail_five_pair_list 2 (buckets j) (buckets (Suc j)))"
      using rail_five_pair_transfer[OF left right overlap, of 2] by simp
    have physical: "seed37_five_window (rev (reflected_physical_word 2 w)) (Suc (cut+j)) =
        aperture_row ?u (?v ! 4) True"
      by (rule rail_growing_later_window[OF dec positive(1) fit growing])
    show ?thesis using joined physical Suc
      by (simp add: rail_coupled_growing_bucket_def add_Suc_right)
  qed
  show ?thesis unfolding rail_coupled_def
  proof (intro conjI)
    show "1 # take (cut-1) (aperture_row prefix 0 True) =
        take cut (rev (reflected_physical_word 2 w))" using prefix_step by simp
    show "\<forall>i<count. seed37_five_window (rev (reflected_physical_word 2 w)) (cut+i) \<in>
        set (rail_coupled_growing_bucket prefix buckets i)" by (intro allI impI; rule image)
  qed
qed

text \<open>The phase index may wrap. The source advances in physical time even
when the finite cover returns. Only the stable right step needs feedback
from the aperture. The image may be enlarged by checked row inclusion.\<close>

lemma rail_coupled_enlarge:
  assumes "rail_coupled cut count buckets prefix chart"
    and "\<And>i. i < count \<Longrightarrow> set (buckets i) \<subseteq> set (target i)"
  shows "rail_coupled cut count target prefix chart"
  using assms unfolding rail_coupled_def by blast

theorem rail_coupled_phase_run:
  fixes right grow :: "'a \<Rightarrow> bool" and next_phase :: "'a \<Rightarrow> 'a"
    and buckets :: "'a \<Rightarrow> nat \<Rightarrow> nat list list"
    and prefix :: "'a \<Rightarrow> nat list" and digit :: "'a \<Rightarrow> nat"
    and word :: "nat \<Rightarrow> nat list"
  assumes pos: "0 < cut" "0 < count"
    and physical: "\<And>n. word (Suc n) = reflected_physical_word 2 (word n)"
    and dec: "\<And>n. reflected_decimal (word n)"
    and room: "\<And>n. cut + count + 4 < length (word n)"
    and width: "\<And>n. right ((next_phase ^^ n) start) \<Longrightarrow>
      length (word (Suc n)) = (if grow ((next_phase ^^ n) start)
        then Suc (length (word n)) else length (word n))"
    and entry: "rail_coupled cut count (buckets start) (prefix start)
      (if right start then word 0 else rev (word 0))"
    and flip: "\<And>p. right (next_phase p) = (\<not> right p)"
    and readout: "\<And>p u. u \<in> set (buckets p 0) \<Longrightarrow> hd u = digit p"
    and driver: "\<And>p. prefix (next_phase p) =
      (if right p then
        if grow p then 1 # take (cut-1) (aperture_row (prefix p) 0 True)
        else aperture_row (prefix p) (5 * threshold5_digit (digit p)) True
       else aperture_row (prefix p) 0 False)"
    and image: "\<And>p i. i < count \<Longrightarrow>
      set ((if right p then
         if grow p then rail_coupled_growing_bucket (prefix p) (buckets p)
         else rail_coupled_right_bucket count (buckets p)
        else rail_coupled_left_bucket (prefix p) (buckets p)) i)
      \<subseteq> set (buckets (next_phase p) i)"
  shows "rail_coupled cut count (buckets ((next_phase ^^ n) start))
      (prefix ((next_phase ^^ n) start))
      (if right ((next_phase ^^ n) start) then word n else rev (word n))"
proof (induction n)
  case 0
  show ?case using entry by simp
next
  case (Suc n)
  let ?p = "(next_phase ^^ n) start"
  let ?b = "buckets ?p"
  let ?x = "prefix ?p"
  let ?out = "if right ?p then rev (word (Suc n)) else word (Suc n)"
  let ?step = "if right ?p then
      if grow ?p then rail_coupled_growing_bucket ?x ?b
      else rail_coupled_right_bucket count ?b
    else rail_coupled_left_bucket ?x ?b"
  have fit: "cut + count + 4 \<le> length (word n)" using room[of n] by simp
  have step: "rail_coupled cut count ?step (prefix (next_phase ?p)) ?out"
  proof (cases "right ?p")
    case False
    have input: "rail_coupled cut count ?b ?x (rev (word n))"
      using Suc.IH False by simp
    have out: "cut + count + 4 \<le> length (reflected_physical_word 2 (word n))"
      using room[of "Suc n"] by (simp add: physical)
    show ?thesis using rail_coupled_left[OF dec pos fit out input]
      by (simp only: False driver physical if_False)
  next
    case facing: True
    have input: "rail_coupled cut count ?b ?x (word n)"
      using Suc.IH facing by simp
    note size = width[OF facing]
    show ?thesis
    proof (cases "grow ?p")
      case growing: True
      have growth: "length (reflected_physical_word 2 (word n)) = Suc (length (word n))"
        using size by (simp only: physical growing if_True)
      show ?thesis using rail_coupled_growing_right[OF dec pos fit growth input]
        by (simp only: facing growing driver physical if_True)
    next
      case False
      have stable: "length (reflected_physical_word 2 (word n)) = length (word n)"
        using size by (simp only: physical False if_False)
      have first: "seed37_five_window (word n) cut \<in> set (?b 0)"
        using input pos(2) unfolding rail_coupled_def by auto
      note feedback = readout[OF first]
      show ?thesis using rail_coupled_stable_right[OF dec pos(2) room stable input]
        by (simp only: facing False driver physical feedback if_True if_False)
    qed
  qed
  have lifted: "rail_coupled cut count (buckets (next_phase ?p)) (prefix (next_phase ?p)) ?out"
    by (rule rail_coupled_enlarge[OF step], rule image, assumption)
  show ?case using lifted by (simp add: funpow.simps flip split: if_splits)
qed

text \<open>For the far chart at tick 3005 only even offsets use the
right-facing rule. Reindex the certified four-column pattern without
expanding its list. The wrap at the end of the 384 phases is included.\<close>

lemma rail_even_birth_at:
  assumes pattern: "seed196_four_birth_pattern bs" and facing: "even n"
  shows "bs ! (n mod 384) = (if n mod 4 = 2 then 1 else 0)"
proof -
  let ?k = "n div 4 + 93"
  have small: "?k mod 96 < 96" by simp
  have pair: "bs ! ((12+4*(?k mod 96)) mod 384) = 0"
    "bs ! ((14+4*(?k mod 96)) mod 384) = 1"
    using pattern small unfolding seed196_four_birth_pattern_def by auto
  have p0: "bs ! ((12+4*?k) mod 384) = 0"
    using pair(1) seed196_block_phase_mod[of ?k 1]
    by (simp add: add.assoc add.commute add.left_commute)
  have p2: "bs ! ((14+4*?k) mod 384) = 1"
    using pair(2) seed196_block_phase_mod[of ?k 3]
    by (simp add: add.assoc add.commute add.left_commute)
  have parity: "even (n mod 4)" using even_mod_even[of 4 n] facing by simp
  have choices: "n mod 4 = 0 \<or> n mod 4 = 2"
    using parity by presburger
  show ?thesis
  proof (cases "n mod 4 = 2")
    case True
    have ix: "14 + 4*?k = 384 + n" using True div_mult_mod_eq[of n 4] by arith
    have slot_birth: "bs ! (n mod 384) = 1" using p2 by (simp only: ix mod_add_self1)
    show ?thesis by (subst if_P[OF True], rule slot_birth)
  next
    case False
    have ix: "12 + 4*?k = 384 + n" using False choices div_mult_mod_eq[of n 4] by arith
    have slot_birth: "bs ! (n mod 384) = 0" using p0 by (simp only: ix mod_add_self1)
    show ?thesis by (subst if_not_P[OF False], rule slot_birth)
  qed
qed

abbreviation rail_151_row where
  "rail_151_row n \<equiv> (reflected_physical_word 2 ^^ (3005+n)) [6,9,1]"

lemma rail_151_width:
  assumes facing: "even n"
  shows "length (rail_151_row (Suc n)) =
    (if n mod 4 = 2 then Suc (length (rail_151_row n)) else length (rail_151_row n))"
proof -
  note step = seed196_certified_growth[of n]
  note birth = rail_even_birth_at[OF seed196_births_four_pattern facing]
  show ?thesis by (simp only: step birth, simp split: if_splits)
qed

lemma rail_151_room:
  "150 + 6 + 4 < length (rail_151_row n)"
proof -
  have bound: "150 + 6 + 4 < (1501::nat) + x + y" for x y by arith
  show ?thesis by (subst seed196_cut151_future[THEN conjunct1], rule bound)
qed

theorem rail_151_physical_schedule:
  fixes buckets :: "nat \<Rightarrow> nat \<Rightarrow> nat list list"
    and prefix :: "nat \<Rightarrow> nat list" and digit :: "nat \<Rightarrow> nat"
  assumes anchor: "buckets 0 = (\<lambda>i. snd (rail_196_151_source_decoded_rows ! i))"
    and initial: "prefix 0 = take 150 nested_origin"
    and readout: "\<And>p u. u \<in> set (buckets p 0) \<Longrightarrow> hd u = digit p"
    and driver: "\<And>p. prefix (Suc p mod 384) =
      (if even p then
        if p mod 4 = 2 then 1 # take (150-1) (aperture_row (prefix p) 0 True)
        else aperture_row (prefix p) (5 * threshold5_digit (digit p)) True
       else aperture_row (prefix p) 0 False)"
    and image: "\<And>p i. i < 6 \<Longrightarrow>
      set ((if even p then
         if p mod 4 = 2 then rail_coupled_growing_bucket (prefix p) (buckets p)
         else rail_coupled_right_bucket 6 (buckets p)
        else rail_coupled_left_bucket (prefix p) (buckets p)) i)
      \<subseteq> set (buckets (Suc p mod 384) i)"
  shows "rail_coupled 150 6 (buckets (n mod 384)) (prefix (n mod 384))
      (if even n then rail_151_row n else rev (rail_151_row n))"
proof -
  let ?next = "\<lambda>p::nat. Suc p mod 384"
  have phase: "(?next ^^ k) 0 = k mod 384" for k
    proof (induction k)
    case 0 show ?case by simp
  next
    case (Suc k)
    show ?case by (simp only: funpow.simps comp_apply Suc.IH mod_Suc_eq)
  qed
  have par: "even (k mod 384) = even k" for k :: nat by (rule even_mod_even) simp
  have grow: "(k mod 384) mod 4 = k mod 4" for k :: nat by (rule mod_mod_cancel) simp
  have step: "rail_151_row (Suc k) = reflected_physical_word 2 (rail_151_row k)" for k
    by (simp only: add_Suc_right funpow.simps comp_apply)
  have width: "length (rail_151_row (Suc k)) =
      (if ((?next ^^ k) 0) mod 4 = 2 then Suc (length (rail_151_row k))
       else length (rail_151_row k))" if "even ((?next ^^ k) 0)" for k
    proof -
    have facing: "even k" using that by (simp only: phase par)
    show ?thesis by (simp only: phase grow rail_151_width[OF facing])
  qed
  have entry: "rail_coupled 150 6 (buckets 0) (prefix 0)
      (if even (0::nat) then rail_151_row 0 else rev (rail_151_row 0))"
    using seed196_rup_anchor_coupled by (simp only: anchor initial even_zero if_True add.right_neutral)
  have flip: "even (?next p) = (\<not> even p)" for p by (simp only: par even_Suc)
  have pos: "0 < (150::nat)" "0 < (6::nat)" by simp_all
  note run = rail_coupled_phase_run[where cut=150 and count=6 and start="0::nat"
      and next_phase="?next" and right=even and grow="\<lambda>p. p mod 4 = 2"
      and word="\<lambda>k. rail_151_row k" and n=n,
      OF pos step seed196_physical_decimal rail_151_room width entry flip readout driver image]
  show ?thesis using run by (simp only: phase par)
qed

ML \<open>
  val checked = @{thms rail_coupled_growing_bucket_def rail_growing_later_window rail_coupled_growing_right
    rail_coupled_enlarge rail_coupled_phase_run rail_even_birth_at rail_151_width
    rail_151_room rail_151_physical_schedule};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted growing rail windows";
\<close>

end
