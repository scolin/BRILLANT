//
// AUTHOR      : Boulanger Jean-Louis
// EMAIL       : jl.boulanger@wanadoo.fr
// FILE        : ABToolsEdition.java
// DESCRIPTION : An appletEditors for get a text and parse it.
 
// RELEASES:
//
//   May 2001   Creation                              V 0.1
//                

// This file is provided WITHOUT ANY WARRANTY either expressed or implied.
// You may study, use, modify, and distribute it for non-commercial purposes.


/**
 * The ABTools
 *
 * @author <a href="mailto:jl.boulanger@wanadoo.fr">Jean-Louis Boulanger</a>
 *
 **/

/**
 * <pre>
 * Synopsis: java ABToolsEdition []
 * </pre>
 **/

import java.io.*;
import java.util.*;

// AWT
import java.awt.event.*;
import java.awt.*;

// SWING
import javax.swing.*;

//import MyToken;
//import MyNode;

//import BLexer;
//import BParser;

import antlr.CharScanner;
import antlr.*;

public class ABToolsEdition 
    extends JFrame  
    implements ActionListener
{

    JTextArea ta;
    String filename = null;

    public ABToolsEdition ()
    {
	Container contentPane = getContentPane();

	setBounds(50,50, 250, 100);

	ta = new JTextArea();
 	JScrollPane jsp = new JScrollPane(ta);
	contentPane.add(jsp,BorderLayout.CENTER);

	// mise en place du Menu

	// pour l'instant il y a juste la sauvegarde mais on peut aussi relire un fichier.

	//Creation de la barre
		JMenuBar jmb = new JMenuBar();

// BEGIN MENU FILE
	JMenu fileMenu = new JMenu("File");
	JMenuItem saveItem = new JMenuItem("Save");
 	saveItem.addActionListener(this);
 	fileMenu.add(saveItem);
 	jmb.add(fileMenu);
// END MENU FILE

	//Activation de la barre
 	setJMenuBar(jmb);

	JToolBar jtb = new JToolBar();
	jtb.add(new CopyAction(this));
	jtb.add(new PasteAction(this));
	jtb.add(new CutAction(this));
	jtb.add(new ParseAction(this));
	contentPane.add(jtb, BorderLayout.NORTH);

	filename = "toto";
    }

    public ABToolsEdition (Container contentPane)
    {
	setBounds(50,50, 250, 100);

	ta = new JTextArea();
 	JScrollPane jsp = new JScrollPane(ta);
 	contentPane.add(jsp,BorderLayout.CENTER);

	JToolBar jtb = new JToolBar();
	jtb.add(new CopyAction(this));
	jtb.add(new PasteAction(this));
	jtb.add(new CutAction(this));
	jtb.add(new ParseAction(this));
	contentPane.add(jtb, BorderLayout.NORTH);

	filename = "toto";
    }

    public void actionPerformed (ActionEvent e)
    {
	saveContent(filename);
    }

    public void loadContent (String f)
    {
	try {
	    FileReader fread = new FileReader(f);
	    ta.read(fread, null);
	    fread.close();
	}
	catch (Exception e)
	{
	    System.err.println("Could not open page :" + f);
	}
    }

    public void saveContent (String f)
    {
	try {
	    FileWriter fw = new FileWriter(f);
	    ta.write(fw);
	    fw.close();
	}
	catch (Exception e)
	{
	    System.err.println("Could not save page :" + f);
	}
    }

    public static void main (String args[])
    {

	ABToolsEdition abed = new ABToolsEdition();
	abed.setVisible(true);
    }

    public void copyText() 
    { 
	ta.copy();
    }

    public void pasteText()
    {
	ta.paste();
    }

    public void cutText()
    {
	ta.cut();
    }

    public void parseText()
    {
	String f = "Essai";

	try {
	    String        s = ta.getText();
	    StringReader is = new StringReader(s);

// Create a scanner that reads from the input stream passed to us
 	    BLexer lexer = new BLexer(is);
	    lexer.setTokenObjectClass("MyToken");
	     
// Add July 2000, information file 
 	    lexer.setFilename(f);

 	    BParser parser = new BParser(lexer);

// Add July 2000
 	    parser.setFilename(f);

 	    System.out.println("\n Compatibility = B CLASSIC \n");
 	    System.out.println("Activing the parsing ");
	     
 	    // Pour mettre en place notre definition des noeuds....
 	    parser.setASTNodeType(MyNode.class.getName());

 	    MyNode.setTokenVocabulary("BTokenTypes");              
	    
	    // start parsing at the compilationUnit rule
	    // option loadLinked indicate if the parser load all linked abstract machine
	    parser.composant(false);

	    System.out.println("End the parsing \n \n");
	}
	catch (Exception e)
	{
	    System.err.println("Could not save page :" + f);
	}
    }

}
