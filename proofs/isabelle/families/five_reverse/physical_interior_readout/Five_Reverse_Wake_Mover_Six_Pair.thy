theory Five_Reverse_Wake_Mover_Six_Pair
  imports Five_Reverse_Wake_Mover_Source
begin

text \<open>A packet is a finite scan of the actual retained low prefix. Its
ending nonzero cell makes the emitted prefix physically visible. The two
scan-state cells remain ordered; the factorization records every full mover
exposed and the exact residual supplied to the next physical pair.\<close>

definition five_wake_mover_packet :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "five_wake_mover_packet count current following_count following a b \<longleftrightarrow>
    0 < count \<and> (\<exists>used unused out gain.
      current = used @ unused \<and> five_wake_scan 7 0 used = (out,(a,b)) \<and>
      out \<noteq> [] \<and> last out \<noteq> 0 \<and>
      [2,9] @ out = concat (replicate gain five_wake_clear_supplier) @ following \<and>
      following_count + 1 = count + gain)"

text \<open>The packet consumes a supplier only after checking its actual
ordered scan and visible output. Its residual is the emitted `following`
word; an unused part of the previous source is not silently reissued.\<close>

lemma five_wake_mover_packet_potential:
  fixes current following :: "nat list" and count following_count a b :: nat
  assumes packet: "five_wake_mover_packet count current following_count following a b"
  shows "4*following_count + length following + 2 \<le> 4*count + length current"
proof -
  obtain used unused out gain where split: "current = used @ unused"
    and scan: "five_wake_scan 7 0 used = (out,(a,b))"
    and factor: "[2,9] @ out = concat (replicate gain five_wake_clear_supplier) @ following"
    and counts: "following_count + 1 = count + gain"
    using packet unfolding five_wake_mover_packet_def by blast
  have output_length: "length out = length used"
    using arg_cong[OF scan, where f="\<lambda>result. length (fst result)"] by simp
  have supplier_length: "length (concat (replicate n five_wake_clear_supplier)) = 4*n" for n
    by (induction n) (simp_all add: five_wake_clear_supplier_def)
  have factor_length: "2 + length out = 4*gain + length following"
    using arg_cong[OF factor, where f=length] by (simp add: supplier_length)
  have source_length: "length current = length used + length unused" using split by simp
  show ?thesis using output_length factor_length source_length counts by arith
qed

lemma five_wake_mover_packet_horizon_potential:
  fixes q :: "nat \<Rightarrow> nat list" and count a b :: "nat \<Rightarrow> nat"
  assumes packets: "\<And>i. i < n \<Longrightarrow>
    five_wake_mover_packet (count i) (q i) (count (Suc i)) (q (Suc i)) (a i) (b i)"
  shows "4*count n + length (q n) + 2*n \<le> 4*count 0 + length (q 0)"
  using packets
proof (induction n)
  case 0
  then show ?case by simp
next
  case (Suc n)
  have prior: "4*count n + length (q n) + 2*n \<le> 4*count 0 + length (q 0)"
    by (rule Suc.IH) (use Suc.prems in auto)
  have step: "4*count (Suc n) + length (q (Suc n)) + 2 \<le> 4*count n + length (q n)"
    by (rule five_wake_mover_packet_potential[OF Suc.prems[of n]]) simp
  show ?case using prior step by arith
qed

corollary five_wake_mover_six_funding_bound:
  fixes q :: "nat \<Rightarrow> nat list" and count a b :: "nat \<Rightarrow> nat"
  assumes packets: "\<And>i. i < 6 \<Longrightarrow>
    five_wake_mover_packet (count i) (q i) (count (Suc i)) (q (Suc i)) (a i) (b i)"
    and funded: "horizon \<le> count 6"
  shows "4*horizon + length (q 6) + 12 \<le> 4*count 0 + length (q 0)"
    "horizon > count 0 \<Longrightarrow> 16 \<le> length (q 0)"
    "length (q 0) \<le> 15 \<Longrightarrow> horizon \<le> count 0"
proof -
  have six: "4*count 6 + length (q 6) + 2*6 \<le> 4*count 0 + length (q 0)"
    by (rule five_wake_mover_packet_horizon_potential
      [where n=6 and q=q and count=count and a=a and b=b]) (rule packets)
  have bound: "4*count 6 + length (q 6) + 12 \<le> 4*count 0 + length (q 0)"
    using six by simp
  show "4*horizon + length (q 6) + 12 \<le> 4*count 0 + length (q 0)"
    using bound funded by arith
  then show "horizon > count 0 \<Longrightarrow> 16 \<le> length (q 0)" by arith
  show "length (q 0) \<le> 15 \<Longrightarrow> horizon \<le> count 0"
    using bound funded by arith
qed

lemma five_wake_mover_packet_physical:
  fixes w suffix current following :: "nat list" and p k h count following_count a b :: nat
  assumes phase: "p < 6" and dec: "reflected_decimal w" and clear: "1 \<le> h"
    and source: "w = five_wake_issued p k h @
      concat (replicate count five_wake_clear_supplier) @ current @ suffix"
    and packet: "five_wake_mover_packet count current following_count following a b"
  shows "\<exists>tail. five_point_two_word w =
    five_wake_issued ((p+1) mod 6) (k+(if p=5 then 1 else 0)) h @
      concat (replicate following_count five_wake_clear_supplier) @ following @ tail"
proof -
  obtain used unused out gain where positive: "0 < count" and split: "current = used @ unused"
    and scan: "five_wake_scan 7 0 used = (out,(a,b))"
    and visible: "out \<noteq> []" "last out \<noteq> 0"
    and factor: "[2,9] @ out = concat (replicate gain five_wake_clear_supplier) @ following"
    and counts: "following_count + 1 = count + gain"
    using packet unfolding five_wake_mover_packet_def by blast
  obtain m where count: "count = Suc m" using positive by (cases count) auto
  have count_step: "following_count = m+gain" using counts count by arith
  have physical: "w = five_wake_issued p k h @
      concat (replicate (Suc m) five_wake_clear_supplier) @ used @ (unused @ suffix)"
    using source split count by (simp only: append_assoc)
  obtain tail where emitted: "five_point_two_word w =
      five_wake_issued ((p+1) mod 6) (k+(if p=5 then 1 else 0)) h @
        concat (replicate m five_wake_clear_supplier) @ [2,9] @ out @ tail"
    using five_wake_supplier_scanned_extension[OF phase dec clear physical scan visible] by blast
  have combined: "concat (replicate m five_wake_clear_supplier) @ [2,9] @ out =
      concat (replicate following_count five_wake_clear_supplier) @ following"
    using factor by (simp only: count_step replicate_add concat_append append_assoc)
  have extend: "concat (replicate m five_wake_clear_supplier) @ [2,9] @ out @ tail =
      concat (replicate following_count five_wake_clear_supplier) @ following @ tail"
    using arg_cong[OF combined, where f="\<lambda>xs. xs @ tail"] by (simp only: append_assoc)
  show ?thesis by (rule exI[of _ tail]) (simp only: emitted extend)
qed

text \<open>The packet induction does not posit a return: every finite step
uses the residual emitted by the preceding physical source. Supplier count
may rise or fall, and is required to stay positive only when it is used.\<close>

theorem five_wake_mover_packet_horizon:
  fixes w suffix :: "nat list" and q :: "nat \<Rightarrow> nat list"
    and count a b :: "nat \<Rightarrow> nat" and p k h n :: nat
  assumes phase: "p < 6" and dec: "reflected_decimal w" and clear: "1 \<le> h"
    and source: "w = five_wake_issued p k h @
      concat (replicate (count 0) five_wake_clear_supplier) @ q 0 @ suffix"
    and packets: "\<And>i. i < n \<Longrightarrow>
      five_wake_mover_packet (count i) (q i) (count (Suc i)) (q (Suc i)) (a i) (b i)"
  shows "\<exists>tail. (five_point_two_word ^^ n) w =
    five_wake_issued ((p+n) mod 6) (k+(p+n) div 6) h @
      concat (replicate (count n) five_wake_clear_supplier) @ q n @ tail"
proof -
  have all: "\<And>i. i \<le> n \<Longrightarrow> \<exists>tail. (five_point_two_word ^^ i) w =
      five_wake_issued ((p+i) mod 6) (k+(p+i) div 6) h @
        concat (replicate (count i) five_wake_clear_supplier) @ q i @ tail"
  proof -
    fix i
    assume "i \<le> n"
    then show "\<exists>tail. (five_point_two_word ^^ i) w =
      five_wake_issued ((p+i) mod 6) (k+(p+i) div 6) h @
        concat (replicate (count i) five_wake_clear_supplier) @ q i @ tail"
    proof (induction i)
      case 0
      show ?case using source phase by simp
    next
      case (Suc i)
      have previous: "i \<le> n" and active: "i < n" using Suc.prems by arith+
      obtain tail where current: "(five_point_two_word ^^ i) w =
        five_wake_issued ((p+i) mod 6) (k+(p+i) div 6) h @
          concat (replicate (count i) five_wake_clear_supplier) @ q i @ tail"
        using Suc.IH[OF previous] by blast
      have pbound: "(p+i) mod 6 < 6" by simp
      have decimal: "reflected_decimal ((five_point_two_word ^^ i) w)"
        by (rule five_wake_iterated_pair_decimal[OF dec])
      obtain rest where emitted: "five_point_two_word ((five_point_two_word ^^ i) w) =
        five_wake_issued ((((p+i) mod 6)+1) mod 6)
          (k+(p+i) div 6 + (if (p+i) mod 6=5 then 1 else 0)) h @
          concat (replicate (count (Suc i)) five_wake_clear_supplier) @ q (Suc i) @ rest"
        using five_wake_mover_packet_physical[OF pbound decimal clear current packets[OF active]] by blast
      have phase_step: "(((p+i) mod 6)+1) mod 6 = (p+Suc i) mod 6" by presburger
      have block_step: "(p+i) div 6 + (if (p+i) mod 6=5 then 1 else 0) = (p+Suc i) div 6"
        by presburger
      show ?case using emitted
        by (simp only: funpow.simps comp_apply phase_step block_step add.assoc; blast)
    qed
  qed
  show ?thesis by (rule all) simp
qed

text \<open>Each packet provides the actual next low source. Its clearance is
reissued, not spent a second time by the generic finite-wake theorem. The
width of each physical pair therefore follows at its own source phase.\<close>

lemma five_wake_mover_packet_six_width:
  fixes w suffix :: "nat list" and q :: "nat \<Rightarrow> nat list"
    and count a b :: "nat \<Rightarrow> nat" and k h :: nat and G :: "int \<Rightarrow> nat"
  assumes dec: "reflected_decimal w" and canonical: "reflected_trim_high w = w"
    and clear: "1 \<le> h"
    and source: "w = five_wake_issued 0 k h @
      concat (replicate (count 0) five_wake_clear_supplier) @ q 0 @ suffix"
    and packets: "\<And>i. i < 6 \<Longrightarrow>
      five_wake_mover_packet (count i) (q i) (count (Suc i)) (q (Suc i)) (a i) (b i)"
    and exterior: "\<And>x. x < 0 \<Longrightarrow> G x = 0"
    and initial: "\<And>x. 0 \<le> x \<Longrightarrow> x < int (14::nat) \<Longrightarrow>
      five_high_physical_face w x = G x"
  shows "int (length ((five_point_two_word ^^ 6) w)) = int (length w) + 12 - 4 -
    (\<Sum>i<6. int (five_high_face_trim ((five_wake_grammar_step ^^ i) G)))"
proof -
  have zero: "(0::nat) < 6" by simp
  have initial_source: "w = five_wake_issued 0 k h @
      (concat (replicate (count 0) five_wake_clear_supplier) @ q 0 @ suffix)"
    using source by (simp only: append_assoc)
  have initial_border: "five_point_border (reflected_padded_source w 0) (reflected_padded_source w 1)"
    using five_wake_issued_border_trim[OF zero initial_source] by blast
  have image: "five_point_image (decimal_lsd_value w)"
    by (rule five_wake_border_image[OF dec initial_border])
  have canonical_at: "reflected_trim_high ((five_point_two_word ^^ i) w) =
      ((five_point_two_word ^^ i) w)" for i
  proof (cases i)
    case 0
    then show ?thesis using canonical by simp
  next
    case (Suc r)
    show ?thesis unfolding Suc
      using five_point_two_canonical[of "(five_point_two_word ^^ r) w"]
      by (simp only: funpow.simps comp_apply)
  qed
  have step: "int (length ((five_point_two_word ^^ Suc i) w)) =
      int (length ((five_point_two_word ^^ i) w)) + 2 - int (five_wake_trim (i mod 6)) -
        int (five_high_face_trim ((five_wake_grammar_step ^^ i) G))" if active: "i < 6" for i
  proof -
    let ?v = "(five_point_two_word ^^ i) w"
    have earlier_packets: "five_wake_mover_packet (count j) (q j) (count (Suc j)) (q (Suc j)) (a j) (b j)"
      if "j < i" for j
      by (rule packets) (use that active in arith)
    obtain tail where current: "?v = five_wake_issued (i mod 6) (k+i div 6) h @
        concat (replicate (count i) five_wake_clear_supplier) @ q i @ tail"
      using five_wake_mover_packet_horizon
        [where w=w and suffix=suffix and q=q and count=count and a=a and b=b and p=0 and k=k and h=h and n=i,
          OF zero dec clear source earlier_packets] by auto
    have issued: "?v = five_wake_issued (i mod 6) (k+i div 6) h @
        (concat (replicate (count i) five_wake_clear_supplier) @ q i @ tail)"
      using current by (simp only: append_assoc)
    have phase: "i mod 6 < 6" by simp
    have decimal: "reflected_decimal ?v" by (rule five_wake_iterated_pair_decimal[OF dec])
    have normalized: "reflected_trim_high ?v = ?v" by (rule canonical_at)
    have time: "0 < h" using clear by arith
    have jpos: "0 < (2::nat)" by simp
    have jcut: "2 \<le> 2 + five_wake_trim (((i mod 6)+0) mod 6)" by simp
    note faces = five_wake_physical_ordered_faces
      [where p="i mod 6" and k="k+i div 6" and T=h and w="?v" and t=0 and j=2,
        OF phase decimal normalized issued time jpos jcut]
    have border: "five_point_border (reflected_padded_source ?v 0) (reflected_padded_source ?v 1)"
      using faces(1) by (simp only: funpow.simps id_apply)
    have high_trim: "five_point_trim (reflected_padded_source (reflected_physical_word 5 ?v) 0)
        (reflected_padded_source (reflected_physical_word 5 ?v) 1) =
      five_high_face_trim (five_high_physical_face ?v)"
      using five_physical_high_face_action(2)[OF decimal normalized border]
      by (simp only: five_high_face_trim_def five_high_physical_face_def)
    have head: "five_high_physical_face w x = G x"
      if "0 \<le> x" "x < int (2+2*i)" for x :: int
    proof -
      have ibound: "int i < 6" using active by simp
      have bound: "x < int (14::nat)" using that(2) ibound
        by (simp only: of_nat_add of_nat_mult of_nat_numeral; linarith)
      show ?thesis by (rule initial[OF that(1) bound])
    qed
    have h0: "five_high_physical_face ?v 0 = (five_wake_grammar_step ^^ i) G 0"
      by (rule five_wake_image_grammar_tight_cone
        [where w=w and n=i and d=2 and j=0 and G=G, OF dec canonical image exterior _ head]) simp_all
    have h1: "five_high_physical_face ?v 1 = (five_wake_grammar_step ^^ i) G 1"
      by (rule five_wake_image_grammar_tight_cone
        [where w=w and n=i and d=2 and j=1 and G=G, OF dec canonical image exterior _ head]) simp_all
    have grammar_trim: "five_high_face_trim (five_high_physical_face ?v) =
      five_high_face_trim ((five_wake_grammar_step ^^ i) G)"
      by (simp only: five_high_face_trim_def h0 h1)
    show ?thesis using faces(5) high_trim grammar_trim
      by (simp only: funpow.simps comp_apply id_apply add_0_right mod_mod_trivial; linarith)
  qed
  have accumulated: "int (length ((five_point_two_word ^^ n) w)) = int (length w) + 2*int n -
      (\<Sum>i<n. int (five_wake_trim (i mod 6))) -
      (\<Sum>i<n. int (five_high_face_trim ((five_wake_grammar_step ^^ i) G)))"
    if "n \<le> 6" for n
    using that
  proof (induction n)
    case 0
    then show ?case by simp
  next
    case (Suc n)
    have earlier: "n \<le> 6" and active: "n < 6" using Suc.prems by arith+
    have number: "int (Suc n) = int n + 1" by simp
    have low: "(\<Sum>i<Suc n. int (five_wake_trim (i mod 6))) =
        (\<Sum>i<n. int (five_wake_trim (i mod 6))) + int (five_wake_trim (n mod 6))"
      by (rule sum.lessThan_Suc)
    have high: "(\<Sum>i<Suc n. int (five_high_face_trim ((five_wake_grammar_step ^^ i) G))) =
        (\<Sum>i<n. int (five_high_face_trim ((five_wake_grammar_step ^^ i) G))) +
        int (five_high_face_trim ((five_wake_grammar_step ^^ n) G))"
      by (rule sum.lessThan_Suc)
    show ?case
      unfolding low high number step[OF active] Suc.IH[OF earlier]
      by (simp add: algebra_simps)
  qed
  have bound: "(6::nat) \<le> 6" by simp
  show ?thesis using accumulated[OF bound] by (simp only: five_wake_six_pair_crop; simp)
qed

text \<open>A six-pair source return keeps the actual final low residual and
finite supplier count. The high grammar is checked only over the demanded
physical cone. Its six-step equality is an explicit premise, not inferred
from the low packets or from a finite prefix alone.\<close>

theorem five_wake_mover_six_pair_source:
  fixes w suffix :: "nat list" and q :: "nat \<Rightarrow> nat list"
    and count a b :: "nat \<Rightarrow> nat" and k h horizon d :: nat and j :: int
    and G :: "int \<Rightarrow> nat"
  assumes dec: "reflected_decimal w" and canonical: "reflected_trim_high w = w"
    and clear: "1 \<le> h"
    and source: "w = five_wake_issued 0 k h @
      concat (replicate (count 0) five_wake_clear_supplier) @ q 0 @ suffix"
    and packets: "\<And>i. i < 6 \<Longrightarrow>
      five_wake_mover_packet (count i) (q i) (count (Suc i)) (q (Suc i)) (a i) (b i)"
    and funded: "horizon \<le> count 6" and size: "4 \<le> d"
    and exterior: "\<And>x. x < 0 \<Longrightarrow> G x = 0"
    and initial: "\<And>x. 0 \<le> x \<Longrightarrow> x < int (d+12) \<Longrightarrow>
      five_high_physical_face w x = G x"
    and returns: "(five_wake_grammar_step ^^ 6) G = G"
    and lower: "0 \<le> j" and upper: "j < int d"
  shows "\<exists>tail. (five_point_two_word ^^ 6) w =
      five_wake_issued 0 (k+1) h @ concat (replicate (count 6) five_wake_clear_supplier) @ q 6 @ tail"
    "five_high_physical_face ((five_point_two_word ^^ 6) w) j = five_high_physical_face w j"
    "int (length ((five_point_two_word ^^ 6) w)) = int (length w) + 12 - 4 -
      (\<Sum>i<6. int (five_high_face_trim ((five_wake_grammar_step ^^ i) G)))"
    "\<And>u. u \<le> horizon \<Longrightarrow> \<exists>tail.
      (five_point_two_word ^^ u) ((five_point_two_word ^^ 6) w) =
        five_wake_issued (u mod 6) (k+1+u div 6) h @
          concat (replicate (count 6-u) five_wake_clear_supplier) @ tail"
proof -
  have zero: "(0::nat) < 6" by simp
  note carried = five_wake_mover_packet_horizon
    [where n=6 and p=0 and k=k and h=h and w=w and suffix=suffix and q=q and count=count and a=a and b=b,
      OF zero dec clear source packets]
  have returned: "\<exists>tail. (five_point_two_word ^^ 6) w =
      five_wake_issued 0 (k+1) h @ concat (replicate (count 6) five_wake_clear_supplier) @ q 6 @ tail"
    using carried by simp
  show "\<exists>tail. (five_point_two_word ^^ 6) w =
      five_wake_issued 0 (k+1) h @ concat (replicate (count 6) five_wake_clear_supplier) @ q 6 @ tail"
    by (rule returned)
  obtain tail where emitted: "(five_point_two_word ^^ 6) w =
      five_wake_issued 0 (k+1) h @ concat (replicate (count 6) five_wake_clear_supplier) @ q 6 @ tail"
    using returned by blast
  have issued: "w = five_wake_issued 0 k h @
      (concat (replicate (count 0) five_wake_clear_supplier) @ q 0 @ suffix)"
    using source by (simp only: append_assoc)
  have border: "five_point_border (reflected_padded_source w 0) (reflected_padded_source w 1)"
    using five_wake_issued_border_trim[OF zero issued] by blast
  have image: "five_point_image (decimal_lsd_value w)" by (rule five_wake_border_image[OF dec border])
  have size2: "2 \<le> d" using size by arith
  have cone: "five_high_physical_face ((five_point_two_word ^^ 6) w) j = (five_wake_grammar_step ^^ 6) G j"
  proof (rule five_wake_image_grammar_tight_cone[where n=6, OF dec canonical image exterior size2 _ lower upper])
    fix x :: int
    assume lo: "0 \<le> x" and hi: "x < int (d+2*6)"
    have upper_x: "x < int (d+12)" using hi by simp
    show "five_high_physical_face w x = G x" by (rule initial[OF lo upper_x])
  qed
  have within: "j < int (d+12)" using upper by simp
  have initial_j: "five_high_physical_face w j = G j" by (rule initial[OF lower within])
  show "five_high_physical_face ((five_point_two_word ^^ 6) w) j = five_high_physical_face w j"
    using cone returns initial_j by simp
  have head14: "five_high_physical_face w x = G x"
    if "0 \<le> x" "x < int (14::nat)" for x :: int
  proof -
    have dsize: "int (4::nat) \<le> int d" using size by simp
    have bound: "x < int (d+12)" using that(2) dsize
      by (simp only: of_nat_add of_nat_numeral; linarith)
    show ?thesis by (rule initial[OF that(1) bound])
  qed
  show "int (length ((five_point_two_word ^^ 6) w)) = int (length w) + 12 - 4 -
      (\<Sum>i<6. int (five_high_face_trim ((five_wake_grammar_step ^^ i) G)))"
    by (rule five_wake_mover_packet_six_width[OF dec canonical clear source packets exterior head14])
  fix u
  assume covered: "u \<le> horizon"
  have remaining: "u \<le> count 6" using covered funded by arith
  have emitted_dec: "reflected_decimal ((five_point_two_word ^^ 6) w)"
    by (rule five_wake_iterated_pair_decimal[OF dec])
  have emitted_source: "(five_point_two_word ^^ 6) w =
      five_wake_issued 0 (k+1) h @ concat (replicate (count 6) five_wake_clear_supplier) @ (q 6 @ tail)"
    using emitted by (simp only: append_assoc)
  show "\<exists>tail. (five_point_two_word ^^ u) ((five_point_two_word ^^ 6) w) =
        five_wake_issued (u mod 6) (k+1+u div 6) h @
          concat (replicate (count 6-u) five_wake_clear_supplier) @ tail"
    using five_wake_supplied_physical_horizon[OF zero emitted_dec clear emitted_source remaining] by simp
qed

text \<open>Two newly factored suppliers require the actual ordered suffix
itself to begin with a supplier. The six digit equations retain the physical
(7,0) inlet and do not assert that any future source exists.\<close>

lemma five_stage_pair_inverse:
  fixes a b c :: nat
  assumes "b < 10" "c < 10"
  shows "2 * (five_stage_digit a b mod 5) + five_stage_digit b c div 5 = b"
proof -
  have small_b: "b div 2 < 5" using assms(1) by (simp add: div_less_iff_less_mult)
  have small_c: "c div 2 < 5" using assms(2) by (simp add: div_less_iff_less_mult)
  have low: "five_stage_digit a b mod 5 = b div 2"
    by (simp only: five_stage_digit_def mod_mult_self4 mod_less[OF small_b])
  have high: "five_stage_digit b c div 5 = b mod 2"
    by (simp add: five_stage_digit_def div_less[OF small_c])
  show ?thesis unfolding low high by (rule mult_div_mod_eq)
qed

lemma five_stencil_pair_inverse:
  assumes "b < 10" "c < 10"
  shows "2 * (five_point_stencil b c d mod 5) + five_point_stencil a b c div 5 =
    five_stage_digit b c"
proof -
  have bound: "five_stage_digit i j < 10" if "j < 10" for i j
    unfolding five_stage_digit_def using that by presburger
  show ?thesis
    using five_stage_pair_inverse[where a="five_stage_digit c d" and b="five_stage_digit b c"
      and c="five_stage_digit a b", OF bound[OF assms(2)] bound[OF assms(1)]]
    by (simp only: five_point_stencil_stage_join five_stage_digit_def)
qed

lemma five_wake_two_supplier_inlet:
  fixes a b c d e f :: nat
  assumes digits: "a < 10" "b < 10" "c < 10" "d < 10" "e < 10" "f < 10"
    and cells: "five_point_stencil 7 0 a = 7" "five_point_stencil 0 a b = 0"
      "five_point_stencil a b c = 2" "five_point_stencil b c d = 9"
      "five_point_stencil c d e = 7" "five_point_stencil d e f = 0"
  shows "a = 2 \<and> b = 9 \<and> c = 7 \<and> d = 0"
proof -
  have zero: "(0::nat) < 10" by simp
  have s1: "five_stage_digit 0 a = 1"
    using five_stencil_pair_inverse[where a=7 and b=0 and c=a and d=b, OF zero digits(1)]
    by (simp add: cells(1,2))
  have s2: "five_stage_digit a b = 4"
    using five_stencil_pair_inverse[where a=0 and d=c, OF digits(1,2)]
    by (simp add: cells(2,3))
  have s3: "five_stage_digit b c = 8"
    using five_stencil_pair_inverse[where a=a and d=d, OF digits(2,3)]
    by (simp add: cells(3,4))
  have s4: "five_stage_digit c d = 5"
    using five_stencil_pair_inverse[where a=b and d=e, OF digits(3,4)]
    by (simp add: cells(4,5))
  have s5: "five_stage_digit d e = 1"
    using five_stencil_pair_inverse[where a=c and d=f, OF digits(4,5)]
    by (simp add: cells(5,6))
  have first: "a = 2"
    using five_stage_pair_inverse[OF digits(1,2), of 0] by (simp add: s1 s2)
  have second: "b = 9"
    using five_stage_pair_inverse[OF digits(2,3), of a] by (simp add: s2 s3)
  have third: "c = 7"
    using five_stage_pair_inverse[OF digits(3,4), of b] by (simp add: s3 s4)
  have fourth: "d = 0"
    using five_stage_pair_inverse[OF digits(4,5), of c] by (simp add: s4 s5)
  show ?thesis by (rule conjI[OF first conjI[OF second conjI[OF third fourth]]])
qed

lemma five_wake_two_supplier_scan_prefix:
  fixes used out :: "nat list" and x y :: nat
  assumes scan: "five_wake_scan 7 0 used = (out,(x,y))"
    and decimal: "list_all (\<lambda>d. d < 10) used"
    and prefix: "take 6 out = [7,0,2,9,7,0]"
  shows "take 4 used = five_wake_clear_supplier"
proof -
  have taken: "length (take 6 out) = 6" using prefix by simp
  have out_enough: "6 \<le> length out"
  proof (rule ccontr)
    assume "\<not> 6 \<le> length out"
    then have short: "length out < 6" by simp
    have "length (take 6 out) = length out"
      using short by (simp add: min_def)
    then show False using taken short by arith
  qed
  have equal_length: "length used = length out"
    using arg_cong[OF scan, where f="\<lambda>z. length (fst z)"] by simp
  have enough: "6 \<le> length used" using out_enough equal_length by simp
  obtain a r1 where u1: "used = a # r1" using enough by (cases used) auto
  have l1: "5 \<le> length r1" using enough u1 by simp
  obtain b r2 where u2: "r1 = b # r2" using l1 by (cases r1) auto
  have l2: "4 \<le> length r2" using l1 u2 by simp
  obtain c r3 where u3: "r2 = c # r3" using l2 by (cases r2) auto
  have l3: "3 \<le> length r3" using l2 u3 by simp
  obtain d r4 where u4: "r3 = d # r4" using l3 by (cases r3) auto
  have l4: "2 \<le> length r4" using l3 u4 by simp
  obtain e r5 where u5: "r4 = e # r5" using l4 by (cases r4) auto
  have l5: "1 \<le> length r5" using l4 u5 by simp
  obtain f rest where u6: "r5 = f # rest" using l5 by (cases r5) auto
  have used: "used = a # b # c # d # e # f # rest"
    using u1 u2 u3 u4 u5 u6 by simp
  have ds: "a < 10" "b < 10" "c < 10" "d < 10" "e < 10" "f < 10"
    using decimal unfolding used by simp_all
  have six: "(6::nat) = Suc (Suc (Suc (Suc (Suc (Suc 0)))))" by simp
  have calculated: "take 6 (fst (five_wake_scan 7 0 used)) =
    [five_point_stencil 7 0 a, five_point_stencil 0 a b,
      five_point_stencil a b c, five_point_stencil b c d,
      five_point_stencil c d e, five_point_stencil d e f]"
    by (simp only: six used five_wake_scan.simps Let_def fst_conv take_Suc_Cons take_0)
  have observed: "take 6 (fst (five_wake_scan 7 0 used)) = [7,0,2,9,7,0]"
    using scan prefix by simp
  have outputs: "[five_point_stencil 7 0 a, five_point_stencil 0 a b,
      five_point_stencil a b c, five_point_stencil b c d,
      five_point_stencil c d e, five_point_stencil d e f] = [7,0,2,9,7,0]"
    using calculated observed by simp
  have cells: "five_point_stencil 7 0 a = 7" "five_point_stencil 0 a b = 0"
    "five_point_stencil a b c = 2" "five_point_stencil b c d = 9"
    "five_point_stencil c d e = 7" "five_point_stencil d e f = 0"
    using outputs by simp_all
  have inlet: "a = 2 \<and> b = 9 \<and> c = 7 \<and> d = 0"
    by (rule five_wake_two_supplier_inlet[OF ds cells])
  show ?thesis using inlet by (simp add: used five_wake_clear_supplier_def)
qed

lemma five_wake_maximal_packet_count:
  fixes current following :: "nat list" and count following_count a b :: nat
  assumes packet: "five_wake_mover_packet count current following_count following a b"
    and decimal: "list_all (\<lambda>d. d < 10) current"
    and maximal: "take 4 current \<noteq> five_wake_clear_supplier"
  shows "following_count \<le> count"
proof -
  obtain used unused out gain where split: "current = used @ unused"
    and scan: "five_wake_scan 7 0 used = (out,(a,b))"
    and factor: "[2,9] @ out = concat (replicate gain five_wake_clear_supplier) @ following"
    and counts: "following_count + 1 = count + gain"
    using packet unfolding five_wake_mover_packet_def by blast
  have small: "gain < 2"
  proof (rule ccontr)
    assume large: "\<not> gain < 2"
    obtain h where first: "gain = Suc h" using large by (cases gain) auto
    obtain r where second: "h = Suc r" using large first by (cases h) auto
    have gain: "gain = Suc (Suc r)" using first second by simp
    have prefix: "take 6 out = [7,0,2,9,7,0]"
      using arg_cong[OF factor, where f="take 8"]
      by (simp add: gain five_wake_clear_supplier_def)
    have source_decimal: "list_all (\<lambda>d. d < 10) used"
      using decimal split by simp
    have inlet: "take 4 used = five_wake_clear_supplier"
      by (rule five_wake_two_supplier_scan_prefix[OF scan source_decimal prefix])
    have len: "4 \<le> length used"
      using arg_cong[OF inlet, where f=length] by (simp add: five_wake_clear_supplier_def)
    have "take 4 current = five_wake_clear_supplier"
      using inlet len by (simp add: split take_append)
    then show False using maximal by contradiction
  qed
  show ?thesis using small counts by arith
qed

theorem five_wake_maximal_packet_horizon:
  fixes q :: "nat \<Rightarrow> nat list" and count a b :: "nat \<Rightarrow> nat"
  assumes packets: "\<And>i. i < n \<Longrightarrow>
    five_wake_mover_packet (count i) (q i) (count (Suc i)) (q (Suc i)) (a i) (b i)"
    and decimal: "\<And>i. i < n \<Longrightarrow> list_all (\<lambda>d. d < 10) (q i)"
    and maximal: "\<And>i. i < n \<Longrightarrow> take 4 (q i) \<noteq> five_wake_clear_supplier"
  shows "count n \<le> count 0"
  using packets decimal maximal
proof (induction n)
  case 0
  then show ?case by simp
next
  case (Suc n)
  have prior: "count n \<le> count 0"
    by (rule Suc.IH) (use Suc.prems in auto)
  have step: "count (Suc n) \<le> count n"
    by (rule five_wake_maximal_packet_count[OF Suc.prems(1,2,3)[of n]]) simp_all
  show ?case using prior step by arith
qed

ML \<open>
  val checked = @{thms five_wake_maximal_packet_horizon five_wake_maximal_packet_count
    five_wake_two_supplier_scan_prefix five_wake_two_supplier_inlet five_wake_mover_packet_potential five_wake_mover_packet_horizon_potential
    five_wake_mover_six_funding_bound five_wake_mover_packet_six_width five_wake_mover_packet_physical five_wake_mover_packet_horizon
    five_wake_mover_six_pair_source};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted six-pair mover source";
\<close>
end
