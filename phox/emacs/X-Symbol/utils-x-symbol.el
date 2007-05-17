(provide 'utils-x-symbol)

(defun utils-x-symbol-get-time ()
  (let ((now (current-time)))
    (+ (float (nth 1 now)) (/ (float (nth 2 now)) 1000000.0))))

(defun utils-x-symbol-find-file (name)
  "Command \\[find-file] with a message for the time spent."
  (interactive "fFile: ")
  (let ((s (utils-x-symbol-get-time)))
    (find-file name)
    (message "sec: %f" (- (utils-x-symbol-get-time) s))))

(defun utils-x-symbol-save-buffer ()
  "Command \\[save-buffer] with a message for the time spent."
  (interactive)
  (set-buffer-modified-p t)
  (let ((s (utils-x-symbol-get-time)))
    (save-buffer)
    (message "sec: %f" (- (utils-x-symbol-get-time) s))))

(defun utils-x-symbol-count-characters ()
  "Counts number of symbol and iso character in buffer."
  (interactive)
  (save-excursion
    (let ((iso 0) (symb 0) (tex 0))
      (goto-char (point-min))
      (while (re-search-forward "[^\000-\177]" nil t)
        (let ((pos+charsym (x-symbol-charsym-after (1- (point)))))
          (when pos+charsym
            (if (plist-get (get (cdr pos+charsym) 'x-symbol-buffer-cstrings)
                           'iso-8859-1)
                (incf iso)
              (incf symb))
            (goto-char (1+ (car pos+charsym))))))
      (goto-char (point-min))
      (while (re-search-forward "\\\\." nil t)
        (incf tex))
      (message "symb: %d, iso: %d, tex: %d" symb iso tex))))
