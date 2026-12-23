theory Even_Reverse_Six_Seams
  imports Even_Reverse_Word_Action
begin

lemma repeat_conjugate_left:
  assumes "x @ a = c @ x"
  shows "x @ repeat_word a n = repeat_word c n @ x"
proof (induction n)
  case 0
  then show ?case by simp
next
  case (Suc n)
  have "x @ repeat_word a (Suc n) = (x @ a) @ repeat_word a n"
    by (simp only: repeat_word.simps append_assoc)
  also have "... = (c @ x) @ repeat_word a n"
    by (simp only: assms)
  also have "... = c @ (x @ repeat_word a n)"
    by (simp only: append_assoc)
  also have "... = c @ (repeat_word c n @ x)"
    by (simp only: Suc.IH)
  also have "... = repeat_word c (Suc n) @ x"
    by (simp only: repeat_word.simps append_assoc)
  finally show ?case .
qed

lemma repeat_conjugate_right:
  assumes "d @ y = y @ b"
  shows "repeat_word d n @ y = y @ repeat_word b n"
proof (induction n)
  case 0
  then show ?case by simp
next
  case (Suc n)
  have "repeat_word d (Suc n) @ y = d @ (repeat_word d n @ y)"
    by (simp only: repeat_word.simps append_assoc)
  also have "... = d @ (y @ repeat_word b n)"
    by (simp only: Suc.IH)
  also have "... = (d @ y) @ repeat_word b n"
    by (simp only: append_assoc)
  also have "... = (y @ b) @ repeat_word b n"
    by (simp only: assms)
  also have "... = y @ repeat_word b (Suc n)"
    by (simp only: repeat_word.simps append_assoc)
  finally show ?case .
qed

lemma seam_left:
  assumes "x @ a = c @ x" "d @ y = y @ b" "x @ q = v @ y"
  shows "(u @ x) @ repeat_word a n @ q @ repeat_word b n @ r =
         u @ repeat_word c n @ v @ repeat_word d n @ (y @ r)"
  using repeat_conjugate_left[OF assms(1), of n]
        repeat_conjugate_right[OF assms(2), of n] assms(3)
  by (metis append_assoc)

lemma seam_right:
  assumes "x @ c = a @ x" "d @ y = y @ b" "q = x @ v @ y"
  shows "u @ repeat_word a n @ q @ repeat_word b n @ r =
         (u @ x) @ repeat_word c n @ v @ repeat_word d n @ (y @ r)"
  using repeat_conjugate_left[OF assms(1), of n]
        repeat_conjugate_right[OF assms(2), of n] assms(3)
  by (metis append_assoc)

lemma six_seam_0:
  "(([1, 4, 3, 5, 1, 2, 0]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) n @ ([4, 3, 5, 1, 2, 0, 0, 5, 4, 5, 0]::nat list) @ repeat_word ([1, 0, 5, 4, 5, 0]::nat list) n @ ([1, 0, 5, 4, 5, 0, 3]::nat list)) = (([1, 4, 3, 5, 1, 2, 0]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) n @ ([4, 3, 5, 1, 2, 0]::nat list) @ repeat_word ([0, 5, 4, 5, 0, 1]::nat list) n @ ([0, 5, 4, 5, 0, 1, 0, 5, 4, 5, 0, 3]::nat list))"
  using seam_left[where u="([1, 4, 3, 5, 1, 2, 0]::nat list)" and x="([]::nat list)" and a="([4, 3, 5, 1, 2, 0]::nat list)" and c="([4, 3, 5, 1, 2, 0]::nat list)" and q="([4, 3, 5, 1, 2, 0, 0, 5, 4, 5, 0]::nat list)" and v="([4, 3, 5, 1, 2, 0]::nat list)" and b="([1, 0, 5, 4, 5, 0]::nat list)" and d="([0, 5, 4, 5, 0, 1]::nat list)" and y="([0, 5, 4, 5, 0]::nat list)" and r="([1, 0, 5, 4, 5, 0, 3]::nat list)" and n=n]
  by (simp add: append_assoc)

lemma six_seam_1:
  "(([1, 3, 2, 5, 2, 3, 0]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) n @ ([3, 2, 5, 2, 3, 0, 1, 0, 5, 4, 5, 0]::nat list) @ repeat_word ([1, 0, 5, 4, 5, 0]::nat list) n @ ([1, 0, 5, 4, 5, 0, 3]::nat list)) = (([1, 3, 2, 5, 2, 3, 0]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) n @ ([3, 2, 5, 2, 3]::nat list) @ repeat_word ([0, 1, 0, 5, 4, 5]::nat list) n @ ([0, 1, 0, 5, 4, 5, 0, 1, 0, 5, 4, 5, 0, 3]::nat list))"
  using seam_left[where u="([1, 3, 2, 5, 2, 3, 0]::nat list)" and x="([]::nat list)" and a="([3, 2, 5, 2, 3, 0]::nat list)" and c="([3, 2, 5, 2, 3, 0]::nat list)" and q="([3, 2, 5, 2, 3, 0, 1, 0, 5, 4, 5, 0]::nat list)" and v="([3, 2, 5, 2, 3]::nat list)" and b="([1, 0, 5, 4, 5, 0]::nat list)" and d="([0, 1, 0, 5, 4, 5]::nat list)" and y="([0, 1, 0, 5, 4, 5, 0]::nat list)" and r="([1, 0, 5, 4, 5, 0, 3]::nat list)" and n=n]
  by (simp add: append_assoc)

lemma six_seam_2:
  "(([1, 3, 2, 5, 2, 3, 0, 3, 2]::nat list) @ repeat_word ([5, 2, 3, 0, 3, 2]::nat list) n @ ([5, 2, 3, 0, 3, 1, 4, 2, 4, 1, 3]::nat list) @ repeat_word ([1, 4, 2, 4, 1, 3]::nat list) n @ ([1, 4, 2, 4, 1, 3, 3]::nat list)) = (([1, 3, 2, 5, 2, 3, 0]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) n @ ([3, 2, 5, 2, 3, 0]::nat list) @ repeat_word ([3, 1, 4, 2, 4, 1]::nat list) n @ ([3, 1, 4, 2, 4, 1, 3, 1, 4, 2, 4, 1, 3, 3]::nat list))"
  using seam_left[where u="([1, 3, 2, 5, 2, 3, 0]::nat list)" and x="([3, 2]::nat list)" and a="([5, 2, 3, 0, 3, 2]::nat list)" and c="([3, 2, 5, 2, 3, 0]::nat list)" and q="([5, 2, 3, 0, 3, 1, 4, 2, 4, 1, 3]::nat list)" and v="([3, 2, 5, 2, 3, 0]::nat list)" and b="([1, 4, 2, 4, 1, 3]::nat list)" and d="([3, 1, 4, 2, 4, 1]::nat list)" and y="([3, 1, 4, 2, 4, 1, 3]::nat list)" and r="([1, 4, 2, 4, 1, 3, 3]::nat list)" and n=n]
  by (simp add: append_assoc)

lemma six_seam_3:
  "(([1, 4, 3, 5, 1, 2, 0, 4, 3]::nat list) @ repeat_word ([5, 1, 2, 0, 4, 3]::nat list) n @ ([5, 1, 2, 0, 4, 3, 1, 4, 2, 4, 1, 3]::nat list) @ repeat_word ([1, 4, 2, 4, 1, 3]::nat list) n @ ([1, 4, 2, 4, 1, 3, 3]::nat list)) = (([1, 4, 3, 5, 1, 2, 0]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) n @ ([4, 3, 5, 1, 2, 0, 4]::nat list) @ repeat_word ([3, 1, 4, 2, 4, 1]::nat list) n @ ([3, 1, 4, 2, 4, 1, 3, 1, 4, 2, 4, 1, 3, 3]::nat list))"
  using seam_left[where u="([1, 4, 3, 5, 1, 2, 0]::nat list)" and x="([4, 3]::nat list)" and a="([5, 1, 2, 0, 4, 3]::nat list)" and c="([4, 3, 5, 1, 2, 0]::nat list)" and q="([5, 1, 2, 0, 4, 3, 1, 4, 2, 4, 1, 3]::nat list)" and v="([4, 3, 5, 1, 2, 0, 4]::nat list)" and b="([1, 4, 2, 4, 1, 3]::nat list)" and d="([3, 1, 4, 2, 4, 1]::nat list)" and y="([3, 1, 4, 2, 4, 1, 3]::nat list)" and r="([1, 4, 2, 4, 1, 3, 3]::nat list)" and n=n]
  by (simp add: append_assoc)

lemma six_seam_4:
  "(([1, 4, 3, 5, 1, 2, 0, 4, 3]::nat list) @ repeat_word ([5, 1, 2, 0, 4, 3]::nat list) n @ ([5, 1, 2, 0, 4, 5, 0, 1, 0, 5, 4, 5, 0]::nat list) @ repeat_word ([1, 0, 5, 4, 5, 0]::nat list) n @ ([1, 0, 5, 4, 5, 0, 3]::nat list)) = (([1, 4, 3, 5, 1, 2, 0]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) n @ ([4, 3, 5, 1, 2, 0]::nat list) @ repeat_word ([4, 5, 0, 1, 0, 5]::nat list) n @ ([4, 5, 0, 1, 0, 5, 4, 5, 0, 1, 0, 5, 4, 5, 0, 3]::nat list))"
  using seam_left[where u="([1, 4, 3, 5, 1, 2, 0]::nat list)" and x="([4, 3]::nat list)" and a="([5, 1, 2, 0, 4, 3]::nat list)" and c="([4, 3, 5, 1, 2, 0]::nat list)" and q="([5, 1, 2, 0, 4, 5, 0, 1, 0, 5, 4, 5, 0]::nat list)" and v="([4, 3, 5, 1, 2, 0]::nat list)" and b="([1, 0, 5, 4, 5, 0]::nat list)" and d="([4, 5, 0, 1, 0, 5]::nat list)" and y="([4, 5, 0, 1, 0, 5, 4, 5, 0]::nat list)" and r="([1, 0, 5, 4, 5, 0, 3]::nat list)" and n=n]
  by (simp add: append_assoc)

lemma six_seam_5:
  "(([1, 3, 2, 5, 2, 3, 0, 3, 2, 5, 2]::nat list) @ repeat_word ([3, 0, 3, 2, 5, 2]::nat list) n @ ([3, 0, 3, 2, 5, 0, 1, 0, 5, 4, 5, 0]::nat list) @ repeat_word ([1, 0, 5, 4, 5, 0]::nat list) n @ ([1, 0, 5, 4, 5, 0, 3]::nat list)) = (([1, 3, 2, 5, 2, 3, 0]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) n @ ([3, 2, 5, 2, 3, 0, 3, 2]::nat list) @ repeat_word ([5, 0, 1, 0, 5, 4]::nat list) n @ ([5, 0, 1, 0, 5, 4, 5, 0, 1, 0, 5, 4, 5, 0, 3]::nat list))"
  using seam_left[where u="([1, 3, 2, 5, 2, 3, 0]::nat list)" and x="([3, 2, 5, 2]::nat list)" and a="([3, 0, 3, 2, 5, 2]::nat list)" and c="([3, 2, 5, 2, 3, 0]::nat list)" and q="([3, 0, 3, 2, 5, 0, 1, 0, 5, 4, 5, 0]::nat list)" and v="([3, 2, 5, 2, 3, 0, 3, 2]::nat list)" and b="([1, 0, 5, 4, 5, 0]::nat list)" and d="([5, 0, 1, 0, 5, 4]::nat list)" and y="([5, 0, 1, 0, 5, 4, 5, 0]::nat list)" and r="([1, 0, 5, 4, 5, 0, 3]::nat list)" and n=n]
  by (simp add: append_assoc)

lemma six_seam_6:
  "(([1, 3, 2, 5, 2, 3, 0, 3, 2, 5]::nat list) @ repeat_word ([2, 3, 0, 3, 2, 5]::nat list) n @ ([2, 3, 0, 3, 2, 4, 1, 3, 1, 4, 2, 4, 1, 3]::nat list) @ repeat_word ([1, 4, 2, 4, 1, 3]::nat list) n @ ([1, 4, 2, 4, 1, 3, 3]::nat list)) = (([1, 3, 2, 5, 2, 3, 0]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) n @ ([3, 2, 5, 2, 3, 0, 3]::nat list) @ repeat_word ([2, 4, 1, 3, 1, 4]::nat list) n @ ([2, 4, 1, 3, 1, 4, 2, 4, 1, 3, 1, 4, 2, 4, 1, 3, 3]::nat list))"
  using seam_left[where u="([1, 3, 2, 5, 2, 3, 0]::nat list)" and x="([3, 2, 5]::nat list)" and a="([2, 3, 0, 3, 2, 5]::nat list)" and c="([3, 2, 5, 2, 3, 0]::nat list)" and q="([2, 3, 0, 3, 2, 4, 1, 3, 1, 4, 2, 4, 1, 3]::nat list)" and v="([3, 2, 5, 2, 3, 0, 3]::nat list)" and b="([1, 4, 2, 4, 1, 3]::nat list)" and d="([2, 4, 1, 3, 1, 4]::nat list)" and y="([2, 4, 1, 3, 1, 4, 2, 4, 1, 3]::nat list)" and r="([1, 4, 2, 4, 1, 3, 3]::nat list)" and n=n]
  by (simp add: append_assoc)

lemma six_seam_7:
  "(([1, 4, 3, 5, 1, 2, 0, 4, 3, 5, 1, 2]::nat list) @ repeat_word ([0, 4, 3, 5, 1, 2]::nat list) n @ ([0, 4, 3, 5, 1, 1, 3, 1, 4, 2, 4, 1, 3]::nat list) @ repeat_word ([1, 4, 2, 4, 1, 3]::nat list) n @ ([1, 4, 2, 4, 1, 3, 3]::nat list)) = (([1, 4, 3, 5, 1, 2, 0]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) n @ ([4, 3, 5, 1, 2, 0, 4, 3, 5, 1]::nat list) @ repeat_word ([1, 3, 1, 4, 2, 4]::nat list) n @ ([1, 3, 1, 4, 2, 4, 1, 3, 1, 4, 2, 4, 1, 3, 3]::nat list))"
  using seam_left[where u="([1, 4, 3, 5, 1, 2, 0]::nat list)" and x="([4, 3, 5, 1, 2]::nat list)" and a="([0, 4, 3, 5, 1, 2]::nat list)" and c="([4, 3, 5, 1, 2, 0]::nat list)" and q="([0, 4, 3, 5, 1, 1, 3, 1, 4, 2, 4, 1, 3]::nat list)" and v="([4, 3, 5, 1, 2, 0, 4, 3, 5, 1]::nat list)" and b="([1, 4, 2, 4, 1, 3]::nat list)" and d="([1, 3, 1, 4, 2, 4]::nat list)" and y="([1, 3, 1, 4, 2, 4, 1, 3]::nat list)" and r="([1, 4, 2, 4, 1, 3, 3]::nat list)" and n=n]
  by (simp add: append_assoc)

lemma six_seam_8:
  "(([1, 4, 3, 5, 1, 2, 0, 4, 3, 5]::nat list) @ repeat_word ([1, 2, 0, 4, 3, 5]::nat list) n @ ([1, 2, 0, 4, 3, 3, 5, 4, 5, 0, 1, 0, 5, 4, 5, 0]::nat list) @ repeat_word ([1, 0, 5, 4, 5, 0]::nat list) n @ ([1, 0, 5, 4, 5, 0, 3]::nat list)) = (([1, 4, 3, 5, 1, 2, 0]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) n @ ([4, 3, 5, 1, 2, 0, 4, 3, 3]::nat list) @ repeat_word ([5, 4, 5, 0, 1, 0]::nat list) n @ ([5, 4, 5, 0, 1, 0, 5, 4, 5, 0, 1, 0, 5, 4, 5, 0, 3]::nat list))"
  using seam_left[where u="([1, 4, 3, 5, 1, 2, 0]::nat list)" and x="([4, 3, 5]::nat list)" and a="([1, 2, 0, 4, 3, 5]::nat list)" and c="([4, 3, 5, 1, 2, 0]::nat list)" and q="([1, 2, 0, 4, 3, 3, 5, 4, 5, 0, 1, 0, 5, 4, 5, 0]::nat list)" and v="([4, 3, 5, 1, 2, 0, 4, 3, 3]::nat list)" and b="([1, 0, 5, 4, 5, 0]::nat list)" and d="([5, 4, 5, 0, 1, 0]::nat list)" and y="([5, 4, 5, 0, 1, 0, 5, 4, 5, 0]::nat list)" and r="([1, 0, 5, 4, 5, 0, 3]::nat list)" and n=n]
  by (simp add: append_assoc)

lemma six_seam_9:
  "(([1, 3, 2, 5, 2, 3, 0, 3, 2, 5, 2, 3]::nat list) @ repeat_word ([0, 3, 2, 5, 2, 3]::nat list) n @ ([0, 3, 2, 5, 2, 4, 4, 5, 0, 1, 0, 5, 4, 5, 0]::nat list) @ repeat_word ([1, 0, 5, 4, 5, 0]::nat list) n @ ([1, 0, 5, 4, 5, 0, 3]::nat list)) = (([1, 3, 2, 5, 2, 3, 0]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) n @ ([3, 2, 5, 2, 3, 0, 3, 2, 5, 2, 4]::nat list) @ repeat_word ([4, 5, 0, 1, 0, 5]::nat list) n @ ([4, 5, 0, 1, 0, 5, 4, 5, 0, 1, 0, 5, 4, 5, 0, 3]::nat list))"
  using seam_left[where u="([1, 3, 2, 5, 2, 3, 0]::nat list)" and x="([3, 2, 5, 2, 3]::nat list)" and a="([0, 3, 2, 5, 2, 3]::nat list)" and c="([3, 2, 5, 2, 3, 0]::nat list)" and q="([0, 3, 2, 5, 2, 4, 4, 5, 0, 1, 0, 5, 4, 5, 0]::nat list)" and v="([3, 2, 5, 2, 3, 0, 3, 2, 5, 2, 4]::nat list)" and b="([1, 0, 5, 4, 5, 0]::nat list)" and d="([4, 5, 0, 1, 0, 5]::nat list)" and y="([4, 5, 0, 1, 0, 5, 4, 5, 0]::nat list)" and r="([1, 0, 5, 4, 5, 0, 3]::nat list)" and n=n]
  by (simp add: append_assoc)

lemma six_seam_10:
  "(([1, 3, 2, 5, 2, 3, 0, 3, 2, 5, 2]::nat list) @ repeat_word ([3, 0, 3, 2, 5, 2]::nat list) n @ ([3, 0, 3, 2, 5, 2, 1, 2, 4, 1, 3, 1, 4, 2, 4, 1, 3]::nat list) @ repeat_word ([1, 4, 2, 4, 1, 3]::nat list) n @ ([1, 4, 2, 4, 1, 3, 3]::nat list)) = (([1, 3, 2, 5, 2, 3, 0]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) n @ ([3, 2, 5, 2, 3, 0, 3, 2, 5, 2, 1]::nat list) @ repeat_word ([2, 4, 1, 3, 1, 4]::nat list) n @ ([2, 4, 1, 3, 1, 4, 2, 4, 1, 3, 1, 4, 2, 4, 1, 3, 3]::nat list))"
  using seam_left[where u="([1, 3, 2, 5, 2, 3, 0]::nat list)" and x="([3, 2, 5, 2]::nat list)" and a="([3, 0, 3, 2, 5, 2]::nat list)" and c="([3, 2, 5, 2, 3, 0]::nat list)" and q="([3, 0, 3, 2, 5, 2, 1, 2, 4, 1, 3, 1, 4, 2, 4, 1, 3]::nat list)" and v="([3, 2, 5, 2, 3, 0, 3, 2, 5, 2, 1]::nat list)" and b="([1, 4, 2, 4, 1, 3]::nat list)" and d="([2, 4, 1, 3, 1, 4]::nat list)" and y="([2, 4, 1, 3, 1, 4, 2, 4, 1, 3]::nat list)" and r="([1, 4, 2, 4, 1, 3, 3]::nat list)" and n=n]
  by (simp add: append_assoc)

lemma six_seam_11:
  "(([1, 4, 3, 5, 1, 2, 0, 4, 3, 5, 1, 2]::nat list) @ repeat_word ([0, 4, 3, 5, 1, 2]::nat list) n @ ([0, 4, 3, 5, 1, 0, 4, 2, 4, 1, 3, 1, 4, 2, 4, 1, 3]::nat list) @ repeat_word ([1, 4, 2, 4, 1, 3]::nat list) n @ ([1, 4, 2, 4, 1, 3, 3]::nat list)) = (([1, 4, 3, 5, 1, 2, 0, 4, 3, 5, 1, 2, 0]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) n @ ([4, 3, 5, 1, 0]::nat list) @ repeat_word ([4, 2, 4, 1, 3, 1]::nat list) n @ ([4, 2, 4, 1, 3, 1, 4, 2, 4, 1, 3, 1, 4, 2, 4, 1, 3, 3]::nat list))"
  using seam_right[where u="([1, 4, 3, 5, 1, 2, 0, 4, 3, 5, 1, 2]::nat list)" and x="([0]::nat list)" and a="([0, 4, 3, 5, 1, 2]::nat list)" and c="([4, 3, 5, 1, 2, 0]::nat list)" and q="([0, 4, 3, 5, 1, 0, 4, 2, 4, 1, 3, 1, 4, 2, 4, 1, 3]::nat list)" and v="([4, 3, 5, 1, 0]::nat list)" and b="([1, 4, 2, 4, 1, 3]::nat list)" and d="([4, 2, 4, 1, 3, 1]::nat list)" and y="([4, 2, 4, 1, 3, 1, 4, 2, 4, 1, 3]::nat list)" and r="([1, 4, 2, 4, 1, 3, 3]::nat list)" and n=n]
  by (simp add: append_assoc)


ML \<open>
  val checked = @{thms repeat_conjugate_left repeat_conjugate_right seam_left seam_right six_seam_0 six_seam_1 six_seam_2 six_seam_3 six_seam_4 six_seam_5 six_seam_6 six_seam_7 six_seam_8 six_seam_9 six_seam_10 six_seam_11};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Even reversal theorem depends on an oracle or skipped proof";
\<close>

end
