//
// AUTHOR      : Boulanger Jean-Louis
// EMAIL       : jl.boulanger@wanadoo.fr
// FILE        : AboutDiaog.java
// DESCRIPTION : The About Windows
 
// RELEASES:
//
//   April 2001   Creation           V 0.1
//


// This file is provided WITHOUT ANY WARRANTY either expressed or implied.
// You may study, use, modify, and distribute it for non-commercial purposes.


/**
 * The ABTools
 *
 * @author <a href="mailto:jl.boulanger@wanadoo.fr">Jean-Louis Boulanger</a>
 *
 **/

package Interface_Graphique;

import java.awt.*;
import java.awt.event.*;
import javax.swing.*;

/**
 * The AboutDialog.
 */
class AboutDialog extends JDialog 
implements Defaults
{
   public AboutDialog() 
   //    public AboutDialog(JFrame parent) 
    {
	//	super(parent, true);
	SwingUtilities.updateComponentTreeUI(this);
	setResizable(false);
	getContentPane().setLayout(new GridBagLayout());
	setSize(330, 138);
	setTitle("About");
	//setLocationRelativeTo(parent);
	
	JLabel label1= new JLabel("ABTools");
	label1.setFont(new Font("dialog", Font.PLAIN, 36));
	
	JLabel label2= new JLabel("ABTools "+ version +" by "+author);
	label2.setFont(new Font("dialog", Font.PLAIN, 14));

	GridBagConstraints constraintsLabel1= new GridBagConstraints();
	constraintsLabel1.gridx = 3; 
	constraintsLabel1.gridy = 0;
	constraintsLabel1.gridwidth = 1; 
	constraintsLabel1.gridheight = 1;
	constraintsLabel1.anchor = GridBagConstraints.CENTER;
	getContentPane().add(label1, constraintsLabel1);

	GridBagConstraints constraintsLabel2= new GridBagConstraints();
	constraintsLabel2.gridx = 2; 
	constraintsLabel2.gridy = 1;
	constraintsLabel2.gridwidth = 2; 
	constraintsLabel2.gridheight = 1;
	constraintsLabel2.anchor = GridBagConstraints.CENTER;
	getContentPane().add(label2, constraintsLabel2);
	
	addWindowListener( new ExtraWindowsMonitor() );
    }

    protected JLabel createLogo() 
    {
	Icon icon = null;
	return new JLabel(icon);
    }

} // End of file AboutDialog.java
