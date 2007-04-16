;;
;;  $State 0.5 $ $Date$ $Revision$
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;;                                                                          ;;
;;                          MODE EMACS pour AF2                             ;;
;;                                                                          ;;
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;;
;;
;; Christophe Raffalli
;; Paul Rozière
;; d'après une ancienne version du mode emacs pour lego (auteur a préciser).
;;
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;;
;; This file has been tested on gnu emacs (Free Software Foundation)
;; 19.34 and 20.*.
;; This version should work on xemacs (tested on xemacs 20.4)
;;
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;;
;; Bogues : 
;
; (?) les inputs du buffer af2-mode ne sont pas pris en compte dans
; l'history du buffer shell.
;
; la completion via les tags ne fonctionne que sur un buffer en gnu emacs,
; et ne fonctionne pas en xemacs. A faire directement.
;;
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;;--------------------------------------------------------------------------;;
;;--------------------------------------------------------------------------;;
;; variables that could be modified by installation 
;;--------------------------------------------------------------------------;;


(defvar af2-default-path nil
  "The default path for af2 (used only if the variable AF2PATH 
is undefined and if it is non-nil.")

(defvar af2-bin-dir "%%BINDIR%%" "The name of the binary for af2.")

(defvar af2-doc-dir "%%DOCDIR%%"
"The name of the root documentation directory for af2.")

(defvar af2-lib-dir "%%LIBDIR%%"
  "The name of the root directory for af2 libraries.")

(defvar af2-etags (concat af2-doc-dir "/tools/af2_etags.sh"))

;;--------------------------------------------------------------------------;;
;;--------------------------------------------------------------------------;;
;;                    user modifiable variables
;;--------------------------------------------------------------------------;;

; If DOCSTRING starts with *, this variable is identified as a user option.
; This means that M-x set-variable and M-x edit-options recognize it.

(defvar af2-local nil "*If non nil send output to local window.")

(defvar af2-frames window-system "*If non nil create another frame for
process window.")

(defvar af2-outline t 
  "*If non nil, outline minor mode for libraries is used.")

(defvar af2-prog-flags "" "*Some options to pass to af2 binary.")

(defvar af2-sym-lock nil 
  "*If non nil, sym-lock is used provided it is available.")

(defvar af2-tags-doc t
  "*If non nil, tags table for af2 text documentation is loaded.")

;; faces:
(defvar af2-font-lock-comment '("pink4" "moccasin" t nil t nil)
  "Face description: LIGHT DARK col-ITALIC col-BOLD font-ITALIC font-BOLD.")
(defvar af2-font-lock-string '("darkgreen" "aquamarine2" nil nil nil nil)
  "Face description: LIGHT DARK col-ITALIC col-BOLD font-ITALIC font-BOLD.")
(defvar af2-font-lock-command '("midnightblue" "lightblue" nil t nil t)
  "Face description: LIGHT DARK col-ITALIC col-BOLD font-ITALIC font-BOLD.")
(defvar af2-font-lock-proof-command '("red" "red" nil t nil t)
  "Face description: LIGHT DARK col-ITALIC col-BOLD font-ITALIC font-BOLD.")
(defvar af2-font-lock-operator '("brown" "lightgray" nil nil nil nil)
  "Face description: LIGHT DARK col-ITALIC col-BOLD font-ITALIC font-BOLD.")

;;--------------------------------------------------------------------------;;
;;--------------------------------------------------------------------------;;
;; variables that should not be modified (or not directly).
;;--------------------------------------------------------------------------;;

(defvar af2-short-prog-name "af2" "The name of the af2 command")

(defvar af2-prog-name (concat af2-bin-dir "/"  af2-short-prog-name) 
  "The name of the af2 command (with full path)")

(defvar af2-tmp-template "/tmp/af2-"
  "Template for the temporary file, created when a region is sent to
the inferior process running af2 (by af2-do-send-region).")

(defvar af2-shell-prompt-pattern "^\\(>\\|%\\)af2\\(>\\|%\\) ")

(defvar af2-process-name "AF2-process")

(defvar af2-shell-map nil "The mode map used in af2 inferior mode for af2 process.")

(defvar af2-mode-map nil "The mode map used in af2-mode (for file editing).")

(defvar af2-load-command "include ")

(defvar af2-process-args nil)

(defvar af2-output "" "last output")

(defvar af2-old-output "" "last -1 output")

(defvar af2-complete-output t "nil if output is not complete.")
; nil tant que la sortie (retour du process af2) n'est pas complète.

(defvar af2-retour nil  "Retour ou non dans le buffer local.")

(defvar af2-force-retour nil " Si non nil, le retour est forcément dans le buffer local (pas un message) -- à revoir.")

(defvar af2-base "" "af2 base to load (can be empty).")

;;--------------------------------------------------------------------------;;
;;
;; Variables which describe af2 syntax.
;;
;;--------------------------------------------------------------------------;;


; pour les trois variables suivantes : les syntaxes pour les
; commentaires et la fin de commande sont utilisées directement, voir
; aussi la définition de comment-start comment-end dans af2-mode.
 
(defvar af2-start-comment-regexp
;  "\\.\\|\\((\\*\\)")
  "(\\*")

(defvar af2-end-comment-regexp
  "\\*)")

(defvar af2-end-command-regexp
  "\\(\\.\\([ \t]\\|$\\)\\)\\|\\(\\*)\\)\\|\\((\\*\\)")

(defvar af2-commands (make-vector 201 0))
; (setq af2-commands (make-vector 201 0))

; utilisé pour la completion dans le mini-buffer pour af2-query (C-c C-q)
; devrait-être produit automatiquement à l'installation (?)
; l'utiliser pour la completion dans le buffer.

(intern "quit" af2-commands)
(intern "flag eq_depth" af2-commands)
(intern "flag eq_breadth" af2-commands)
(intern "flag trace_pmatch" af2-commands)
(intern "flag trace_trivial" af2-commands)
(intern "flag axiom_does_matching" af2-commands)
(intern "flag trivial_depth" af2-commands)
(intern "write " af2-commands)
(intern "cst " af2-commands)
(intern "pred " af2-commands)
(intern "Cst " af2-commands)
(intern "total " af2-commands)
(intern "new_elim " af2-commands)
(intern "new_intro " af2-commands)
(intern "new_rewrite " af2-commands)
(intern "elim_after_intro " af2-commands)
(intern "auto_elim " af2-commands)
(intern "def " af2-commands)
(intern "local " af2-commands)
(intern "apply " af2-commands)
(intern "absurd " af2-commands)
(intern "rename " af2-commands)
(intern "rewrite " af2-commands)
(intern "rewrite_hyp " af2-commands)
(intern "unfold " af2-commands)
(intern "unfold_hyp " af2-commands)
(intern "compile " af2-commands)
(intern "compute " af2-commands)
(intern "include " af2-commands)
(intern "path " af2-commands)
(intern "goal " af2-commands)
(intern "intro " af2-commands)
(intern "intros " af2-commands)
(intern "instance " af2-commands)
(intern "trivial " af2-commands)
(intern "use " af2-commands)
(intern "rmh " af2-commands)
(intern "slh " af2-commands)
;(intern "axiom " af2-commands)
(intern "elim " af2-commands)
(intern "from " af2-commands)
(intern "next" af2-commands)
(intern "undo" af2-commands)
(intern "abort" af2-commands)
(intern "goals " af2-commands)
(intern "claim " af2-commands)
(intern "depend" af2-commands)
(intern "priority " af2-commands)
(intern "search " af2-commands)
(intern "save " af2-commands)
(intern "edel rewrite " af2-commands)
(intern "edel elim " af2-commands)
(intern "edel intro " af2-commands)
(intern "edel total " af2-commands)
(intern "edel elim_after_intro " af2-commands)
(intern "del " af2-commands)
(intern "eshow rewrite" af2-commands)
(intern "eshow intro" af2-commands)
(intern "eshow elim_after_intro" af2-commands)
(intern "eshow total" af2-commands)
(intern "eshow elim" af2-commands)
(intern "constraints" af2-commands)


;;--------------------------------------------------------------------------;;
;;--------------------------------------------------------------------------;;
;;
;; La variable d'environnement AF2PATH
;;
;;--------------------------------------------------------------------------;;

(if (getenv "AF2PATH") () 
  (if (not (eq af2-default-path nil)) 
      (setenv "AF2PATH" af2-default-path)))


;;--------------------------------------------------------------------------;;
;;--------------------------------------------------------------------------;;
;;                      PARAMÉTRAGE du MODE outline
;;--------------------------------------------------------------------------;;


(setq af2-outline-title-regexp "\\((\\*[ \t\n]*title =\\)")
(setq af2-outline-section-regexp "\\((\\*\\*+\\)")
(setq af2-outline-save-regexp "\\((\\*#\\)")
(setq 
 af2-outline-theo-regexp 
 "\\((\\*lem\\)\\|\\((\\*prop\\)\\|\\((\\*fact\\)\\|\\((\\*theo\\)\\|\\((\\*def\\)\\|\\((\\*cst\\)")
(setq 
 af2-outline-theo2-regexp 
 "\\(lem\\)\\|\\(prop\\)\\|\\(fact\\)\\|\\(theo\\)\\|\\(def\\)\\|\\(cst\\)\\|\\(claim\\)\\|\\(new_\\)")

(setq 
  af2-outline-regexp 
  (concat 
   af2-outline-title-regexp "\\|" 
   af2-outline-section-regexp "\\|" 
   af2-outline-save-regexp "\\|" 
   af2-outline-theo-regexp "\\|" 
   af2-outline-theo2-regexp))

(setq af2-outline-heading-end-regexp "\\(\\*)[ \t]*\n\\)\\|\\(\\.[ \t]*\n\\)")

(if af2-outline
    (add-hook 'af2-mode-hook '(lambda()(outline-minor-mode 1)))
  )

(defun af2-outline-level()
  "Find the level of current outline heading in some af2 libraries."
  (let ((retour 0))
    (save-excursion
      (cond ((looking-at af2-outline-title-regexp) 1)
	    ((looking-at af2-outline-section-regexp)
	     (min 6 (- (match-end 0) (match-beginning 0)))) ; valeur maxi 6
	    ((looking-at af2-outline-theo-regexp) 7)
	    ((looking-at  (concat af2-outline-save-regexp "\\|"
				 af2-outline-theo2-regexp )
			 ) 8)
	    )
      )))


;;--------------------------------------------------------------------------;;
;;--------------------------------------------------------------------------;;
;;                       CLEFS et MENUS : af2-mode-map
;;--------------------------------------------------------------------------;;

(if af2-mode-map
    ()
;;--------------------------------------------------------------------------;;
;;                               keys
;;--------------------------------------------------------------------------;;
  (setq af2-mode-map (make-sparse-keymap "Af2"))

  (define-key af2-mode-map [(control c) (control s)] 'af2-pop-to-shell)
;  (define-key af2-mode-map [(control c) (control f)] 'af2-pop-to-shell-frame)
  (define-key af2-mode-map [(control c) (control i)] 'af2-save-buffer-load-file)
  (define-key af2-mode-map [(control j)] 'af2-send-line)
  (define-key af2-mode-map [(control c) (control j)] 'af2-send-line-alt)
  (define-key af2-mode-map [(control c) (control r)] 'af2-send-region)
  (define-key af2-mode-map [(control c) (control p)] 'af2-send-paragraph)
  (define-key af2-mode-map [(control c) (control b)] 'af2-send-buffer)
  (define-key af2-mode-map [(control c) (control c)] 'af2-interrupt)
  (define-key af2-mode-map [(control c) (control u)] 'af2-undo)
  (define-key af2-mode-map [(control c) (control a)] 'af2-abort)
  (define-key af2-mode-map [(control c) (control g)] 'af2-goals)
  (define-key af2-mode-map [(control c) (control q)] 'af2-query)
  (define-key af2-mode-map [(control c) (control d)] 'af2-kill-buffer)
  (define-key af2-mode-map [(control c) (meta d)] 'af2-delete-symbol-around-point)
   
;;--------------------------------------------------------------------------;;
;;                       menus
;;--------------------------------------------------------------------------;;


  (require 'easymenu) ; offre une syntaxe commune à fsf emacs et xemacs

  (defvar af2-commands-menu
    '(["Pop to the buffer running Af2" af2-pop-to-shell t]
;      ["Start Af2 shell in a new frame" af2-pop-to-shell-frame t]
      ["Send line to Af2" af2-send-line t]
      ["Send line to Af2 (alt)" af2-send-line-alt t]
      ["Send region to Af2" af2-send-region t]
      ["Send buffer to Af2" af2-send-buffer t]
      ["Undo" af2-undo t]
      ["Abort" af2-abort t]
      ["Goals" af2-goals t]
      ["Send command"  af2-query t]
      ["Kill Af2" af2-kill-buffer t]
;      ["------------------" nil nil]
      ["Delete symbol around cursor" af2-delete-symbol-around-point t]
      ["Delete symbol" af2-delete-symbol t]
      )
    "A list of menu items for af2 commands"
)


;;--------------------------------------------------------------------------;;
;; sous-menu pour les tags
;;--------------------------------------------------------------------------;;


  (defvar af2-tags-menu 
		    '(
		      ["create a tags table for local buffer" af2-tags-create-local-table t]
                      ["------------------" nil nil]
;		      ["load table" af2-tags-load-table t]
		      ["add table"               af2-tags-add-table       t]
		      ["add local table"         af2-tags-add-local-table t]
		      ["add table for libraries" af2-tags-add-lib-table   t]
		      ["add table for text doc"  af2-tags-add-doc-table   t]
		      ["reset tags table list"   af2-tags-reset-table     t]
                      ["------------------" nil nil]
		      ["Find theorem, definition ..." find-tag t]
		      ["complete theorem, definition ..." complete-tag t]
		      )
		    "A list of menu item for af2 help and completion using tags."
		    )

;;--------------------------------------------------------------------------;;
;; sous-menu pour la configuration 
;;--------------------------------------------------------------------------;;

  (defvar af2-config-menu
    '(
      ["Af2 shell in a new frame"
       af2-toggle-frame-buffer
       :style radio
       :selected af2-frames
       ]
      ["Output in local buffer"
       af2-toggle-local 
       :style radio 
       :selected af2-local]
      ["Program extraction enabled"
       af2-prog-flags-extract-toggle
       :style radio
       :selected (string-equal af2-prog-flags "-f")
       ]
      )
    "A list of menu items for af2 configuration."
    )

(defvar af2-config-menu-sup-19 nil "A supplementary list of menu items for af2 configuration needed only for fsf emacs 19.")

(if (and  (not (string-match "XEmacs\\|Lucid" emacs-version)) 
	  (= emacs-major-version 19))
    (setq af2-config-menu-sup-19
	  '(
	    ["Af2 shell in the same frame"
	     af2-toggle-frame-buffer
	     :style radio
	     :selected (not af2-frames)
	     ]
	    ["No output in local buffer"
	     af2-toggle-local 
	     :style radio 
	     :selected (not af2-local)]
	    ["Program extraction disabled"
	     af2-prog-flags-extract-toggle
	     :style radio
	     :selected (string-equal af2-prog-flags "")
	     ]
	    )
	  )
  )

(setq af2-config-menu (append af2-config-menu af2-config-menu-sup-19))

;;--------------------------------------------------------------------------;;
;; sous-menu pour l'extraction
;;--------------------------------------------------------------------------;;

(defvar  af2-extract-menu
  '(["extract" af2-extract t]
    ["Compile theorem under cursor" af2-compile-theorem-around-point t]
    )
  "A list of menu items for program extraction in af2."
  )

;;--------------------------------------------------------------------------;;
;; menu principal
;;--------------------------------------------------------------------------;;

  (easy-menu-define af2-mode-menu af2-mode-map "Menu keymap for af2 mode."
		    (cons "Af2"
			  (append
			   af2-commands-menu
			   '(["------------------" nil nil])
			   (cons (cons "Help and completion"
				       af2-tags-menu)
				 nil)
			   '(["------------------" nil nil])
			   (cons (cons "Extraction" 
				       af2-extract-menu)
				 nil)
			   '(["------------------" nil nil])
			   (cons (cons "Configuration"
				       af2-config-menu)
				 nil)
			   '(["------------------" nil nil])
			   ))
		    )
)		      
;; fin de la définition des menus

;;--------------------------------------------------------------------------;;
;;--------------------------------------------------------------------------;;
;;
;;                      SYNTAX TABLE
;;
;;--------------------------------------------------------------------------;;

(defvar af2-mode-syntax-table nil
  "Syntax table in use in af2-mode buffers.")

(if af2-mode-syntax-table
    ()
  (setq af2-mode-syntax-table (make-syntax-table))
  (modify-syntax-entry ?( "()1" af2-mode-syntax-table)
  (modify-syntax-entry ?) ")(4" af2-mode-syntax-table)
  (modify-syntax-entry ?* ". 23" af2-mode-syntax-table)
  (modify-syntax-entry ?$ "w" af2-mode-syntax-table)
  (modify-syntax-entry ?_ "w" af2-mode-syntax-table)
  (modify-syntax-entry ?. "w" af2-mode-syntax-table))

;(condition-case () (require 'font-lock) (error ()))

;;--------------------------------------------------------------------------;;
;;--------------------------------------------------------------------------;;
;;
;;                           HIGHLIGHTING
;;
;;--------------------------------------------------------------------------;;

(defvar af2-window-system
  (or (and (boundp 'window-system) window-system)
      (and (fboundp 'console-type) (or (eq (console-type) 'x)
				       (eq (console-type) 'win32))))
  "Are we running under a window system?")

(defconst af2-with-xemacs (string-match "XEmacs" emacs-version))

(defun af2-setup-face ()
  (let* ((use-fonts
	  (or (and (boundp 'font-lock-use-fonts)
		   font-lock-use-fonts
		   (not (and (boundp 'font-lock-use-colors)
			     font-lock-use-colors)))
	      (and (fboundp 'device-class)
		   (eq (device-class) 'mono))
	      (and (not (fboundp 'device-class))
		   (fboundp 'x-display-color-p)
		   (not (x-display-color-p)))))
	 (light-bg
	  (if af2-window-system
	      (if af2-with-xemacs
		  (if (and (fboundp 'color-rgb-components)
			   (< (apply '+ (color-rgb-components
					 (make-color-specifier
					  [default background])))
			      (* (apply '+
					(color-rgb-components
					 (make-color-specifier "white")))
				 0.6))) nil t)
		(let ((param (cdr (assq 'background-color
					(frame-parameters)))))
		  (cond
		   ((boundp 'font-lock-background-mode)
		    (if (eq font-lock-background-mode 'dark) nil t))
		   ((eq system-type 'ms-dos)
		    (if (string-match "light" param) t nil))
		   ((and param (fboundp 'x-color-values)
			 (< (apply '+ (x-color-values param))
			    (* (apply '+ (x-color-values "white"))
			       0.6))) nil)
		   (t t))))))
	 (default-color (if light-bg "black" "white")))
    (progn
      (defun af2-make-face-italic (face)
	(condition-case nil (make-face-italic face) (error nil)))
      (defun af2-make-face-bold (face)
	(condition-case nil (make-face-bold face) (error nil)))
      (defun af2-make-face-unitalic (face)
	(condition-case nil (make-face-unitalic face) (error nil)))
      (defun af2-make-face-unbold (face)
	(condition-case nil (make-face-unbold face) (error nil)))
      
      (defun af2-make-face (name)
	(let ((desc (eval (intern name)))
	      (face (intern (concat name "-face"))))
	  (if (facep face) ()
	    (make-face face)
	    (set-face-foreground
	     face (if use-fonts default-color
		    (if light-bg (nth 0 desc) (nth 1 desc))))
	    (if use-fonts
		(progn
		  (if (nth 4 desc) (af2-make-face-italic face)
		    (af2-make-face-unitalic face))
		  (if (nth 5 desc) (af2-make-face-bold face)
		    (af2-make-face-unbold face)))
	      (if (nth 2 desc) (af2-make-face-italic face)
		(af2-make-face-unitalic face))
	      (if (nth 3 desc) (af2-make-face-bold face)
		(af2-make-face-unbold face))))))
      
      
      (mapcar 'af2-make-face
	      '("af2-font-lock-comment"
		"af2-font-lock-string"
		"af2-font-lock-operator"
		"af2-font-lock-command"
		"af2-font-lock-proof-command")))))

(defconst af2-font-lock-syntax
  '((?` . ".") (?\" . "."))
  "Syntax changes for Font-Lock.")
  
(defun af2-install-font-lock ()
  (if (and (featurep 'font-lock)
	   (or af2-window-system af2-with-xemacs))
      (progn
	(af2-setup-face)
	(if (and (featurep 'sym-lock) af2-sym-lock)
	    (progn
	      (setq sym-lock-color
		    (face-foreground 'af2-font-lock-operator-face))
	      (if (not sym-lock-keywords)
		  (sym-lock af2-sym-lock-keywords))))
	(make-variable-buffer-local 'font-lock-defaults)
	(setq font-lock-defaults
	      (list 'af2-font-lock-keywords t nil af2-font-lock-syntax))
	(font-lock-set-defaults)
	(if (not (or af2-with-xemacs font-lock-mode)) (font-lock-mode 1))
	'font-lock)))

(defconst af2-font-lock-keywords
  (list
;commands
   '("(\\*\\([^*]\\|\\*+[^*)]\\)*\\(\\*+)\\|\\**$\\)"
    0 'af2-font-lock-comment-face t)
   '("\"\\([^\\\"]\\|\\\\.\\)*\""
    0 'af2-font-lock-string-face t)
    (cons (concat "\\([ \t]\\|^\\)\\("
       "\\(Cst\\)\\|"
       "\\(Import\\)\\|"
       "\\(Use\\)\\|"
       "\\(Sort\\)\\|"
       "\\(new_\\(\\(intro\\)\\|\\(elim\\)\\|\\(rewrite\\)\\)\\)\\|"
       "\\(a\\("
       (concat
	"\\(dd_path\\)\\|"
	"\\(uthor\\)"
	"\\)\\)\\|")
       "\\(c\\("
       (concat
	"\\(laim\\)\\|"
	"\\(ose_def\\)"
	"\\)\\)\\|")
       "\\(d\\(\\(e\\(f\\|l\\)\\)\\|\\(ocuments\\)\\|\\(epend\\)\\)\\)\\|"
       "\\(e\\("
       (concat 
	"\\(lim_after_intro\\)\\|"
	"\\(xport\\)\\|"
	"\\(del\\)\\|"
	"\\(show\\)"
	"\\)\\)\\|")
       "\\(flag\\)\\|"
       "\\(goal\\)\\|"
       "\\(in\\("
       (concat
	"\\(clude\\)\\|"
	"\\(stitute\\)"
	"\\)\\)\\|")
       "\\(p\\(\\(ath\\)\\|\\(r\\(\\(int_sort\\)\\|\\(iority\\)\\)\\)\\)\\)\\|"
       "\\(quit\\)\\|"
       "\\(s\\(\\(ave\\)\\|\\(earch\\)\\)\\)\\|"
       "\\(t\\(" 
       (concat
	"\\(ex\\(_syntax\\)?\\)\\|"
	"\\(itle\\)"
	"\\)\\)")
       "\\)[ \t.]")
      '(0 'af2-font-lock-command-face t))
;proof command
    (cons (concat "\\([ \t]\\|^\\)\\("
       "\\(a\\("
       (concat
	"\\(bort\\)\\|"
	"\\(bsurd\\)\\|"
	"\\(pply\\)\\|"
	"\\(xiom\\)"
	"\\)\\)\\|")
       "\\(constraints\\)\\|"
       "\\(elim\\)\\|"
       "\\(from\\)\\|"
       "\\(goals\\)\\|"
       "\\(in\\("
       (concat
	"\\(tros?\\)\\|"
	"\\(stance\\)"
	"\\)\\)\\|")
       "\\(l\\("
       (concat
	"\\(ocal\\)\\|"
	"\\(efts?\\)"
	"\\)\\)\\|")
       "\\(next\\)\\|"
       "\\(r\\(\\(ewrite\\(_hyp\\)?\\)\\|\\(ename\\)\\|\\(mh\\)\\)\\)\\|"
       "\\(slh\\)\\|"
       "\\(trivial\\)\\|" 
       "\\(u\\("       
       (concat
	"\\(se\\)\\|"
	"\\(ndo\\)\\|"
	"\\(nfold\\(_hyp\\)?\\)\\)\\)") 
       "\\)[ \t.]")
      '(0 'af2-font-lock-proof-command-face t))))

;; to change this table, xfd -fn '-adobe-symbol-*--12-*' may be
;; used to determine the symbol character codes.
(defvar af2-sym-lock-keywords
  '((">=" 0 1 179)
    ("<=" 0 1 163)
    ("!=" 0 1 185)
    (":<" 0 1 206)
    ("[^:]\\(:\\)[^:=]" 1 7 206)
    ("\\\\/" 0 1 36)
    ("/\\\\" 0 1 34)
    ("\\<or\\>" 0 3 218) 
    ("&" 0 1 217) 
    ("<->" 0 1 171)
    ("-->" 0 1 222)
    ("->" 0 1 174)
    ("~" 0 1 216))
  "If non nil: Overrides default Sym-Lock patterns for Af2.")

;;--------------------------------------------------------------------------;;
;;--------------------------------------------------------------------------;;
;;
;;                            af2-mode
;;
;;--------------------------------------------------------------------------;;

(defun af2-mode ()
  "Major mode for editing af2 code.
Paragraphs are separated by blank lines only.
Delete converts tabs to spaces as it moves back.

Default key bindings:
=====================

Line Feed  -  Send current sentence to af2 and insert a carriage return if
              the following line is empty.
C-c C-s    -  Pop to the af2 window.
C-c C-i    -  Save the buffer, and send a \"include file\".
C-c C-r    -  Send region (point and mark) to af2.
C-c C-p    -  Send paragraph to af2.
C-c C-b    -  Send whole buffer to af2.
C-c C-c    -  Interrupt af2.
C-c C-u    -  Send undo command to af2.
C-c C-a    -  Send abort command to af2.
C-c C-g    -  Send goals command to af2.
C-c C-d    -  Kill the af2 process buffer.
C-c C-q    -  Query for a command to be send to af2 (completion is possible 
              and no final dot is needed).
C-c M-d    -  Send a delete command to af2 for the symbol which name is under
              the cursor.

Mode map
========
\\{af2-mode-map}"
  (interactive)
  (kill-all-local-variables)
  (use-local-map af2-mode-map)
  (easy-menu-add af2-mode-menu)
  (setq major-mode 'af2-mode)
  (setq mode-name "AF2-mode")
  (define-abbrev-table 'af2-mode-abbrev-table ())
  (set-syntax-table af2-mode-syntax-table)
  (make-local-variable 'comment-start)
  (setq comment-start "(* ")
  (make-local-variable 'comment-end)
  (setq comment-end " *)")
  (make-local-variable 'comment-column)
  (setq comment-column 32)
  (make-local-variable 'comment-start-skip)
  (setq comment-start-skip "(\\*+ *")
  (make-local-variable 'comment-multi-line)
  (setq comment-multi-line t)
  (setq local-abbrev-table af2-mode-abbrev-table)
  ;; A paragraph is seperated by blank lines or ^L only.
  (make-local-variable 'paragraph-start)
  (setq paragraph-start (concat "^[\t ]*$\\|" page-delimiter))
  (make-local-variable 'paragraph-separate)
  (setq paragraph-separate paragraph-start)
  (make-local-variable 'require-final-newline) ; Always put a new-line
  (setq require-final-newline t)	       ; in the end of file
  (make-local-variable 'outline-heading-end-regexp)
  (setq outline-heading-end-regexp af2-outline-heading-end-regexp)
  (make-local-variable 'outline-regexp)
  (setq outline-regexp af2-outline-regexp)
  (make-local-variable 'outline-level)
  (setq outline-level 'af2-outline-level)
  (af2-install-font-lock)
  (auto-fill-mode)
  (run-hooks 'af2-mode-hook)		; Run the hook
  )


;;--------------------------------------------------------------------------;;
;;
;;                  af2-shell -- af2-process-filter
;; 
;;--------------------------------------------------------------------------;;

(defun af2-shell ()
  "Inferior shell invoking af2."
  (interactive)
  (if (not (and af2-process-name 
		(processp (get-process af2-process-name))
		(eq (process-status af2-process-name) 'run)))
      (progn
	(save-excursion			; Process is not running
	    (setq af2-base 
		  (read-file-name "Which base to read : " 
				  af2-base af2-base nil nil))
	    (message (concat "Starting " af2-process-name 
			     " with base " af2-base " ..."))
					; start up a new process
	    (require 'comint)
	    (setq af2-process-name
		  (concat
		   "Inferior " af2-short-prog-name " " af2-prog-flags))
	    (set-buffer
	     (make-comint af2-process-name
			  (if (= (string-to-char af2-prog-name) ?~)
			      (expand-file-name af2-prog-name)
			    af2-prog-name ) 
			  nil 
			  af2-base
			  af2-prog-flags))
	    (erase-buffer)		; Erase the buffer if a previous
					; process died in there
; pour le moment : essentiellement af2-shell-map = comint-mode-map
	    (if af2-shell-map
		()
; attention : en xemacs  les keymap ne sont pas des listes
	      (setq af2-shell-map (copy-keymap comint-mode-map))
	      )
	    (define-key af2-shell-map [(control j)] 'comint-send-input)
	    (use-local-map af2-shell-map)
	    (make-local-variable 'comint-prompt-regexp)
	    (setq comint-prompt-regexp af2-shell-prompt-pattern)
	    (make-local-variable 'comint-process-echoes)
	    (setq comint-process-echoes nil)
	    (setq major-mode 'af2-shell)
	    (setq mode-name "AF2-two")
;
	    (set-process-filter
	     (get-process af2-process-name) 'af2-process-filter)
	    (af2-install-font-lock)
	    (run-hooks 'af2-shell-hook)
	    (sleep-for 2))
	(message (concat "Starting " af2-process-name "... done."))
	)
    )
  )


; (setq count 0)  ; déboguage

(defun af2-process-filter (proc str)
  (let ((curw (selected-window))
        (curb (current-buffer))
	(curf (selected-frame))
	(pop-up-windows t)
	(pop-up-frames af2-frames)
	(process (concat "*" af2-process-name "*"))
	(cur-pos 0)
	(str-pos 0)
	(deleted nil)
	)
;; insertion de la chaine de sortie dans le process-buffer
    (set-buffer process)
    (goto-char (point-max))
    (if  (setq str (af2-delete-first-prompt str))
	(if (or (not str)(eq str ""))(message "%s" "Nothing to send")
	  (insert str)
; la fonction af2-process-filter peut-etre appelée plusieurs
; fois pour une même commande.
;    (setq count (+ 1 count)) ; déboguage
	  (set-marker (process-mark proc) (point-max))
	  (let ((win (get-buffer-window (get-buffer process) t)))
	    (if win
		(progn
		  (select-window win)
		  (set-buffer process))
; ce qui suit semble inutile et crée des problèmes au lancement de
; af2-shell avec af2-local = t
;	(if af2-local (set-buffer process)(pop-to-buffer process))
	      (pop-to-buffer process)
	      )
	    )
	  (goto-char (point-max))
;; fin de la partie process-buffer
;;
;; retour dans le buffer local :
;	  (while (not (eq (current-buffer) curb)) (set-buffer curb))
	  (set-buffer curb)
;; si c'est le debut d'une nouvelle sortie
	  (if af2-complete-output
	      (progn  
		(setq af2-complete-output nil)
		(setq af2-old-output af2-output)
		(setq af2-output str))
;; sinon on est en cours de sortie, 
;; on stocke la chaîne de retour dans af2-output
	    (setq af2-output (concat af2-output str)))
;
;; si str se termine par un prompt c'est une fin de commande :
	  (setq str-pos (string-match 
			 "\\(\r\\|\t\\| \\|\n\\)*\\(>af2>\\)\\|\\(%af2%\\) " 
			 af2-output 1))
	  (if str-pos
	      (progn
;		(set-buffer curb)
		(setq af2-complete-output t)
		(if af2-retour
		    (progn
;
;; efface un eventuel commentaire dans le buffer courant commençant par 
;; (*§	  
;		      (let (max)
;			(save-excursion
;			  (setq max (af2-search-forward-end-command)))
;			(setq deleted
;			      (af2-erase-comment "§" max t))
;			)
		      (setq cur-pos (point))
		      (if (search-forward-regexp
			   (concat "\\." 
				   "\\|" 
				   "\\(" 
				   af2-start-comment-regexp 
				   "\\)")
			   (point-max) t)
			  (progn
			    (if (eq (char-after (point)) ?§)
				(progn 
				  (backward-char)
				  (backward-char)
				  (setq cur-pos (point))
				  (if (not (eq 
					    (search-forward-regexp
					     af2-end-comment-regexp
					     (point-max) 
					     t) 
					    nil))
				      (progn
					(delete-region cur-pos (point))
					(setq deleted t))
				    (goto-char cur-pos)))
			      (goto-char cur-pos))
			    ))
;; fin effacement

;
;; on détermine le mode preuve ou commande d'après la forme du prompt
;; de la chaine af2-old-output (%af2% pour le mode preuve)
		      (if (or (string-match "\\(\r\\|\t\\| \\|\n\\)*\n*%af2% "
					    af2-old-output)
			      af2-force-retour)
;; soit que l'on soit en train de prouver, soit que cela soit demandé
;; explicitement, sortie dans le buffer local
			  (progn
			    (af2-local-output-format af2-output)
			    (if (and deleted (eq (char-after (point)) ?\n))
				(forward-char)
			      (insert "\n")))
;; sinon c'est une commande avec  sortie dans le mini-buffer
			(message (substring af2-output 0 str-pos)))
		      ))
		))
	  (select-window curw)
	  (select-frame curf)
      ))
    ))
;; fin de la définition de af2-process-filter

(defun af2-delete-first-prompt(str)
  "delete all prompts in beginning of str, except one"
  (if(string-match 
     "\\(\\(\r\\|\t\\| \\|\n\\)*\\(>af2>\\|%af2%\\) \\)*."  
     str)
    (substring str (- (match-end 0)1) nil)))


(defun af2-local-output-format(str)
"Argument is a string sent by af2 process which is formatted and inserted
in af2 buffer between comments after the corresponding proof command. 
The prefix string for comments is (*§ for proof commands except (*# for 
the save command.
The third character has no interpretation for af2-process. In case the third 
character is §, the corresponding comment can be erased and replace by a 
new one."
  (let ((str-pos 0)
	(old-str-pos 0)
	str1 
;	(count 0)
	)
    (if(eq (string-match
	    "\\(\\(\\(\r\\|\t\\| \\|\n\\)*%af2%\\(\r\\|\t\\| \\|\n\\)*\\)+\\)"
	    str)
	   0)
	(setq str (substring str 
			     (-(match-end 0)1) nil)))
    (if (string-match "Theorem\n" str)
	(insert "(*# ")
      (insert "(*§ " ))
    (while(progn
	    (setq old-str-pos str-pos)
	    (setq str-pos (string-match "\n" str (+ 1 str-pos)))
	    )
;     (setq count (+ 1 count))
;      (insert (number-to-string count))
      (setq str1 (substring  str old-str-pos str-pos))
      (cond ( (equal str1 "\n") (setq str1 nil))
	    ( (equal str1 "\nNew goal is:")(setq str1 nil))
	    ( (equal str1 "\nNew goals are:")(setq str1 nil))
	    ( (equal str1 "\nCurrent goal now is:")(setq str1 nil))
	    ( (string-match "proof ...." str1)(setq str1 nil))
	    ( str1 (insert str1)))
      )
  (insert "\n*)")
  ))

(defun af2-erase-comment(regexp &optional max stop)
"Erase after current point the next comment such that something
matching regexp follows immediately (*, do nothing elsewhere. Return t
if something is deleted nil elsewhere.
An optional second argument bounds the search; it is a buffer position.
The match found must not extend after that position.  nil is equivalent
to (point-max).
 Optional third argument if t, means  stop search at first comment.
"
(interactive "sregexp :" )
(let ((cur-pos (point))
      (deleted nil)
      next-comment-pos
      erase-pos
      )
  (save-excursion 
    (search-forward-regexp af2-start-comment-regexp max t)
    (setq next-comment-pos (match-beginning 0))
    )
  (if
      (search-forward-regexp (concat af2-start-comment-regexp regexp) max t)
      (progn
	(setq erase-pos (match-beginning 0))
	(if (eq stop (eq  next-comment-pos erase-pos))
	    (if (search-forward-regexp af2-end-comment-regexp max t)
		(progn
		  (delete-region erase-pos (point))
		  (setq deleted t))
	      (progn
		(goto-char cur-pos)
		(error "no end comment.")))
	  (goto-char cur-pos)
	  )
	)
    )
  deleted
  )
)

;; fin effacement
;;--------------------------------------------------------------------------;;
;;--------------------------------------------------------------------------;;
;;
;;                                COMMANDES
;;
;;--------------------------------------------------------------------------;;


(defun af2-interrupt ()
  "command to interrupt the af2 process."
  (interactive)
  (save-excursion
    (set-buffer (concat "*" af2-process-name "*"))
    (comint-interrupt-subjob)))

(defun af2-kill-buffer ()
  "Kill the af2 process buffer."
  (interactive)
  (if af2-frames
      (delete-frame (window-frame 
		     (get-buffer-window 
		      (get-buffer (concat "*" af2-process-name "*")) "visible")
		     )))
  (kill-buffer (concat "*" af2-process-name "*"))
  (setq af2-retour nil)
  (setq af2-force-retour nil)
  (setq af2-output nil)
  (setq af2-old-output nil)
  )

(defun af2-pop-to-shell ()
  "Pop to the buffer running af2."
  (interactive)
  (af2-shell)
  (let ((pop-up-windows t)
	(pop-up-frames af2-frames)
	(process (concat "*" af2-process-name "*"))
	(win 
	 (get-buffer-window (get-buffer (concat "*" af2-process-name "*")) "visible"))
	)
      (if win
	  (progn
	    (set-buffer process)
	    (select-window win)
	    (raise-frame (window-frame win))
	    (set-mouse-position (window-frame win)0 0)	    
	    )
	(pop-to-buffer process))
      ))


(defun af2-save-buffer-load-file ()
  "Save the buffer, and send a `include file' to the inferior shell
running af2."
  (interactive)
  (let (file)
    (if (setq file (buffer-file-name))	; Is the buffer associated
	(progn				; with file ?
	  (save-buffer)
	  (af2-shell)
	  (message (concat "loading " file "..."))
	  (send-string af2-process-name
		       (concat af2-load-command "\"" file "\".\n")))
      (error "Buffer not associated with file."))))


(defvar af2-do-send-region-called-p nil
  "Has af2-do-send-region been called previously.")

(defun af2-do-send-string (str &optional retour)
  "Send a string to af2 process,  affects the comportment of
af2-process-filter :  the variable af2-retour is set to optional argument
or to nil without the optional argument."
  (setq af2-retour retour)
  (save-excursion
    (set-buffer (concat "*" af2-process-name "*"))
    (goto-char (point-max))
    (insert (concat str "\n")))
  (send-string af2-process-name (concat str "\n"))
  )

(defun af2-do-send-region (point1 point2)
  "Send region. As send-region only can handle what ever the
system sets as the default, we have to make a temporary file."
  ;; Remove temporary files when we leave emacs
  (if (not af2-do-send-region-called-p)
      (progn
	(add-hook 'kill-emacs-hook 'af2-remove-tmp-files)
	(setq af2-tmp-file (make-temp-name "/tmp/af2."))
	(setq af2-do-send-region-called-p t)))
  (write-region point1 point2 af2-tmp-file nil 'dummy)
  (write-region "\n" nil af2-tmp-file t 'dummy)
  (message "Using temporary file: %s" af2-tmp-file)
  (af2-do-send-string
   ;; string to send: use file;
   (concat af2-load-command "\"" af2-tmp-file "\".")))

(defun af2-do-send-region-d (point1 point2  &optional retour)
  "Send region directly."
  (af2-do-send-string (buffer-substring point1 point2) retour))

(defun af2-remove-tmp-files ()
  "Remove the temporary file, created by af2do-send-region."
  (message "Removing the temporary file created by af2-mode...")
  (condition-case ()
      (delete-file af2-tmp-file)
    (error ()))
  (message "Removing the temporary file created by af2-mode... done."))

(defun af2-send-region ()
  "Send region to inferior shell running af2."
  (interactive)
  (af2-shell)
  (let (start end)
    (save-excursion
      (setq end (point))
      (exchange-point-and-mark)
      (setq start (point)))
    (af2-do-send-region start end)))

(defun af2-send-paragraph ()
  "Send a paragraph to inferior shell running af2."
  (interactive)
  (af2-shell)
  (let (start end)
    (save-excursion
      (condition-case ()
	  (progn
	    (backward-paragraph)
	    (setq start (point)))
	(error (setq start (point-min))))
      (condition-case ()
	  (progn
	    (forward-paragraph)
	    (setq end (point)))
	(error (setq end (point-max)))))
    (af2-do-send-region start end)))


(defun af2-search-forward-end-command () 
  (let (start cur-char cur-pos (level 0) (non-trouve t))
  (while non-trouve
    (if (search-forward-regexp af2-end-command-regexp (point-max) t) 
	(progn
	  (setq cur-pos (match-beginning 0))
	  (setq cur-char (char-after cur-pos))
	  (if (eq cur-char ?.) 
	      (if (eq level 0) (setq non-trouve nil))
	    (if (eq cur-char ?\()
		(setq level (+ level 1))
	      (if (eq cur-char ?*) 
		  (setq level (- level 1))))))
      (error "No end command or bad comments"))
    (if (< level 0) (error "No command inside comments")))
  (match-end 0)))

(defun af2-search-backward-end-command () 
  (let (start cur-char cur-pos (level 0) (non-trouve t))
    (while non-trouve
      (if (search-backward-regexp af2-end-command-regexp (point-min) t)
	  (progn
	    (setq cur-pos (match-beginning 0))
	    (setq cur-char (char-after cur-pos))
	    (if  (eq cur-char ?.)
		(if (eq level 0) (setq non-trouve nil))
	      (if (eq cur-char ?*)
		  (setq level (+ level 1))
		(if (eq cur-char ?\() 
		    (setq level (- level 1))))))
	(if (eq level 0)
	    (progn 
	      (setq cur-pos (point-min))
	      (setq non-trouve nil))
	  (error "No end command or bad comments")))
      (if (< level 0) (error  "No command inside comments")))
    (goto-char cur-pos)
    (setq cur-char (char-after cur-pos))
    (if (eq cur-char ?.) 
	(forward-char 2)
      (if (and (eq cur-char ?\() (> cur-pos (point-min)))
	  (forward-char 2)
	(if (eq cur-char ?*) 
	    (forward-char 2))))
    (point)))


(defun af2-send-line (&optional toggle) 
  "Send a line to inferior shell running af2, 
   without argument or nil argument
   output in process window (af2-local : nil),
   or output in local buffer (af2-local : t)
   with argument non-nil reverse it."
  (interactive "P")
  (af2-shell)
  (let (start end)
    (progn
;     back by one character if possible
      (condition-case () 
	  (if (or 
	       (eq (point) (point-max)) 
	       (eq (char-after (point)) ?\n)) (backward-char))
        (error ()))
      (setq start (af2-search-backward-end-command))
      (goto-char start)
      (setq end (af2-search-forward-end-command))

      (af2-do-send-region-d start end (eq af2-local (not toggle)))
      (if (eq (char-after (point)) ?\n) (forward-char)))))

(defun af2-send-line-alt ()
  "Equivalent to (af2-send-line t)"
  (interactive)
  (af2-send-line t))

(defun af2-send-buffer ()
  "Send the buffer to inferior shell running af2."
  (interactive)
  (af2-shell)
  (af2-do-send-region (point-min) (point-max)))

(defun af2-undo ()
  "Send undo to af2"
  (interactive)
  (af2-shell)
  (af2-do-send-string "undo."))

(defun af2-abort ()
  "Send undo to af2"
  (interactive)
  (af2-shell)
  (af2-do-send-string "abort."))

(defun af2-goals ()
  "Send undo to af2"
  (interactive)
  (af2-shell)
  (af2-do-send-string "goals."))

(defun af2-query ()
  "Query for a command to be sent to af2"
  (interactive)
  (af2-shell)
  (let ((minibuffer-local-completion-map minibuffer-local-completion-map))
    (define-key minibuffer-local-completion-map " " 'self-insert-command)
    (af2-do-send-string (concat 
			 (completing-read "command: " af2-commands 
					nil nil) "."))))

;;--------------------------------------------------------------------------;;
;;
;;    Deleting symbols
;;
;;--------------------------------------------------------------------------;;


(defun af2-delete-symbol(symbol)
  "Interactive function : 
ask for a symbol and send a delete command to af2 for it."
  (interactive "ssymbol : ")
  (af2-do-send-string (concat "del " symbol ".\n")))

(defun af2-delete-symbol-around-point()
"Interactive function : 
send a delete command to af2 for the symbol whose name is under the cursor."
  (interactive)
  (let (start end)
    (save-excursion
      (forward-word -1)
      (setq start (point))
      (forward-word 1)
      (setq end (point)))
    (if (char-equal (char-after (- end 1)) ?.)(setq end (- end 1)))
    (af2-delete-symbol (buffer-substring start end))))

;;--------------------------------------------------------------------------;;
;;--------------------------------------------------------------------------;;
;; program extraction.
;;
;; note : program extraction is still experimental
;;--------------------------------------------------------------------------;;

(defun af2-compile-theorem(name)
  "Interactive function : 
ask for the name of a theorem and send a compile command to af2 for it."
  (interactive "stheorem : ")
  (af2-do-send-string (concat "compile " name ".\n")))

(defun af2-compile-theorem-around-point()
"Interactive function : 
send a compile command to af2 for the theorem which name is under the cursor."
  (interactive)
  (let (start end)
    (save-excursion
      (forward-word 1)
      (setq start (point))
      (forward-word -1)
      (setq end (point)))
    (af2-compile-theorem (buffer-substring start end))))

;; a faire
;; af2-compile-last-theorem
;; af2-compile-all-theorems

(defun af2-extract (&optional toggle)

"send output command to af2 in order to obtain programs 
extracted from compiled theorems."

(interactive "P")
(setq af2-force-retour t)
(af2-do-send-string "output." (eq af2-local (not toggle)))
;(setq af2-force-retour nil)
)
;; à modifier pour que, avec un argument optionnel, la sortie soit
;; envoyée dans un nouveau buffer. Actuellement c'est envoyé dans le
;; mini-buffer ce qui est sans intérêt.


;;--------------------------------------------------------------------------;;
;;--------------------------------------------------------------------------;;
;;                            configuration
;;--------------------------------------------------------------------------;;

(defun af2-toggle-frame-buffer()
  "toggle between af2 shell in local frame and af2 shell in a new frame"
  (interactive)
(if  (and af2-process-name 
	  (processp (get-process af2-process-name))
	  (eq (process-status af2-process-name) 'run))
    (error "kill af2-process first !"))
  (setq af2-frames (equal af2-frames (not window-system)))
  )

(defun af2-toggle-local()
  "toggle between output in local buffer or not"
  (interactive)
  (setq af2-local (not af2-local))
  )

(defun af2-prog-flags-modify(option)
"ask for a string that is an option to pass to af2 binary"
(interactive "soption :")
; pas d'analyse de la réponse, 
; probablement pas moyen de passer deux options ainsi
(if (string-equal option "") ; à modifier  une suite de blancs
    (message "no option passed to af2 binary.")
  (message (format  "option %s passed to af2 binary." option ))
  )
(if  (and af2-process-name 
	  (processp (get-process af2-process-name))
	  (eq (process-status af2-process-name) 'run))
    (message "Warning : no effects without starting a new af2 process !")
  )
(setq af2-prog-flags option)
)


(defun af2-prog-flags-extract()
"pass option -f to af2 binary. A program can be extracted from
proof of theorem_name with :
compile theorem_name.
output."
(interactive)
(af2-prog-flags-modify "-f"))

; encore une fonction qui devrait être redéfinie en cas d'autres
; options possibles que -f

(defun af2-prog-flags-extract-toggle()
"toggle between extraction mode and ordinary mode for af2 process."
(interactive)
(cond ((string-equal af2-prog-flags "") (af2-prog-flags-extract))
      ((string-equal af2-prog-flags "-f") (af2-prog-flags-modify ""))
      (t (error "option must be empty or -f, use af2-prog-flags-modify.")))
)

(defun af2-prog-flags-erase()
"no option to af2 binary."
(interactive)
(af2-prog-flags-modify ""))

;;--------------------------------------------------------------------------;;
;;--------------------------------------------------------------------------;;
;;                         gestion des TAGS
;;--------------------------------------------------------------------------;;

; sous xemacs, visit-tags-table n'a pas d'argument optionnel. Sous gnu emacs :

; Normally M-x visit-tags-table sets the global value of `tags-file-name'.
; With a prefix arg, set the buffer-local value instead.

; mieux vaut sous gnu emacs gérer la variable tags-table-list, qui
; n'existe pas sous xemacs.
; Sous xemacs il faut gérer la variable tag-table-alist qui n'existe pas
; sous gnu emacs.

;(defun af2-tags-load-table(table)
;  "load tags table"
;  (interactive "D directory, location of a file named TAGS to load : ")
;  (visit-tags-table table 4)
;  )

;(defun af2-tags-doc-table()
;  "tags in text documentation"
;  (interactive)
;  (visit-tags-table (concat af2-doc-dir "/text/") 4)
;  )

;(defun af2-tags-lib-table()
;  "tags in libraries"
;  (interactive)
;  (visit-tags-table af2-lib-dir 4)
;  )



(defun af2-tags-add-table(table)
  "add tags table"
  (interactive "D directory, location of a file named TAGS to add : ")
  (if af2-with-xemacs
      (let ((association (cons buffer-file-name table)))
	(if (member association tag-table-alist)
	    (message (concat table " already loaded."))
	  (setq tag-table-alist (cons association tag-table-alist))))
; gnu emacs
    (if (member table tags-table-list)
	(message (concat table " already loaded."))
;    (make-local-variable 'tags-table-list) ; ne focntionne pas
      (setq tags-table-list (cons table tags-table-list))
      )
    )
  )

(defun af2-tags-reset-table()
  "Set tags-table-list to nil."
  (interactive)
;  (make-local-variable 'tags-table-list)
  (if af2-with-xemacs
      (setq tag-table-alist (remassoc buffer-file-name tag-table-alist))
    (setq tags-table-list nil))
  )

(defun af2-tags-add-doc-table()
  "Add tags in text documentation."
  (interactive)
  (af2-tags-add-table (concat af2-doc-dir "/text/TAGS"))
  )

(defun af2-tags-add-lib-table()
  "Add tags in libraries."
  (interactive)
  (af2-tags-add-table (concat af2-lib-dir "TAGS"))
  )
 
(defun af2-tags-add-local-table()
  "Add the tags table created with function af2-create-local-table."
  (interactive)
  (af2-tags-add-table (concat buffer-file-name "TAGS"))
  )

(defun af2-tags-create-local-table()
  "create table on local buffer"
  (interactive)
  (shell-command (concat af2-etags 
			 " -o " 
			 (file-name-nondirectory (buffer-file-name))
			 "TAGS "
			 (file-name-nondirectory (buffer-file-name))))
  )

;; default

(if af2-tags-doc (add-hook 'af2-mode-hook 'af2-tags-add-doc-table))


;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;  end of file  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
