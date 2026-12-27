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
    and clear: "1 \<le> h" and low_width: "length (q 0) = 15"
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

ML \<open>
  val checked = @{thms five_wake_mover_packet_six_width five_wake_mover_packet_physical five_wake_mover_packet_horizon
    five_wake_mover_six_pair_source};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted six-pair mover source";
\<close>
end
